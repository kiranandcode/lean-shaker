import Lean

/-!
Read the target's compiled environment using the same Lean that built it.
This module describes kernel reachability. It never deletes source declarations.
-/

open Lean
namespace Shaker

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "defn"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/- Module IDs and names are emitted separately from display strings, so
   e.g. an escaped number in a name cannot alias a numeric name component. -/
def rawName (n : Name) : Json := Json.arr (go n #[]).reverse where
  go : Name → Array Json → Array Json
    | .anonymous, a => a
    | .str p s, a => go p (a.push (.str s))
    | .num p i, a => go p (a.push (toJson i))

def binder : BinderInfo → Json
  | .default => .str "default"
  | .implicit => .str "implicit"
  | .strictImplicit => .str "strictImplicit"
  | .instImplicit => .str "instImplicit"

structure Arena where
  exprIds : ExprStructMap Nat := {}
  expressions : Array Json := #[]
  levelIds : Std.HashMap Level Nat := {}
  levels : Array Json := #[]
  deriving Inhabited

abbrev Scan := StateM Arena

partial def levelId (u : Level) : Scan Nat := do
  if let some i := (← get).levelIds[u]? then return i
  let node : Array Json ← match u with
    | .zero => pure #[.str "zero"]
    | .succ x => pure #[.str "succ", toJson (← levelId x)]
    | .max x y => pure #[.str "max", toJson (← levelId x), toJson (← levelId y)]
    | .imax x y => pure #[.str "imax", toJson (← levelId x), toJson (← levelId y)]
    | .param n => pure #[.str "param", rawName n]
    | .mvar i => pure #[.str "mvar", rawName i.name]
  let i := (← get).levels.size
  modify fun s => { s with levels := s.levels.push (.arr node), levelIds := s.levelIds.insert u i }
  return i

/-- Intern by structural equality. Alpha-equivalence would discard binder details.
    Metadata payloads are not part of the exported kernel term. -/
partial def exprId (e : Expr) : Scan Nat := do
  let key := ExprStructEq.mk e
  if let some i := (← get).exprIds[key]? then return i
  let node : Array Json ← match e with
    | .bvar i => pure #[.str "bvar", toJson i]
    | .fvar i => pure #[.str "fvar", rawName i.name]
    | .mvar i => pure #[.str "mvar", rawName i.name]
    | .sort u => pure #[.str "sort", toJson (← levelId u)]
    | .const n us => pure #[.str "const", rawName n, toJson (← us.mapM levelId)]
    | .app f a => pure #[.str "app", toJson (← exprId f), toJson (← exprId a)]
    | .lam n t b bi => pure #[.str "lam", rawName n, binder bi, toJson (← exprId t), toJson (← exprId b)]
    | .forallE n t b bi => pure #[.str "forall", rawName n, binder bi, toJson (← exprId t), toJson (← exprId b)]
    | .letE n t v b nd => pure #[.str "let", rawName n, toJson nd, toJson (← exprId t),
                                toJson (← exprId v), toJson (← exprId b)]
    | .lit (.natVal v) => pure #[.str "nat", .str (toString v)]
    | .lit (.strVal v) => pure #[.str "str", .str v]
    | .proj n i b => pure #[.str "proj", rawName n, toJson i, toJson (← exprId b)]
    | .mdata _ b => pure #[.str "mdata", toJson (← exprId b)]
  let i := (← get).expressions.size
  modify fun s => { s with expressions := s.expressions.push (.arr node), exprIds := s.exprIds.insert key i }
  return i

def describe (info : ConstantInfo) (owner : Name) : Scan Json := do
  let body := info.value? (allowOpaque := true)
  let typeId ← exprId info.type
  let valueId ← body.mapM exprId
  let mut rules := #[]
  if let .recInfo r := info then
    for rule in r.rules do
      let rhsId ← exprId rule.rhs
      rules := rules.push <| Json.mkObj [("ctor", rawName rule.ctor),
        ("nfields", toJson rule.nfields), ("rhsId", toJson rhsId)]
  return Json.mkObj [
    ("name", toJson info.name.toString),
    ("module", toJson owner.toString),
    ("kind", toJson (kind info)),
    ("nameParts", rawName info.name),
    ("levelParams", toJson (info.levelParams.map rawName)),
    ("typeId", toJson typeId), ("valueId", toJson valueId), ("rules", Json.arr rules),
    ("typeHash", toJson (toString (hash info.type))),
    ("valueHash", toJson ((body.map fun e => toString (hash e)).getD ""))]

/-- Include opaque and theorem bodies, projections, mutual declarations and
    generated recursor rules. -/
def dependencies (env : Environment) (info : ConstantInfo) : NameSet := Id.run do
  let mut ds := info.getUsedConstantsAsSet
  for id in info.all do
    ds := ds.insert id
  match info with
  | .inductInfo i =>
    let recName := mkRecName i.name
    if let some (.recInfo _) := env.find? recName then
      ds := ds.insert recName
  | .ctorInfo c => ds := ds.insert c.induct
  | .recInfo r =>
    for rule in r.rules do
      ds := (ds.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return ds

def inspect (env : Environment) (roots : List String) : IO Json := do
  let imports := env.header.moduleNames
  let mut pending := roots.map String.toName
  let mut seen : Std.HashSet Name := {}
  let mut modules : NameSet := {}
  let mut decls : Array (ConstantInfo × Name) := #[]
  while !pending.isEmpty do
    let id :: rest := pending | break
    pending := rest
    if seen.contains id then continue
    seen := seen.insert id
    let some info := env.find? id
      | throw <| IO.userError s!"Unknown declaration {id}"
    let some idx := env.getModuleIdxFor? id
      | throw <| IO.userError s!"Missing module for {id}"
    let some owner := imports[idx]?
      | throw <| IO.userError s!"Invalid module index for {id}"
    modules := modules.insert owner
    decls := decls.push (info, owner)
    for dep in dependencies env info do
      unless seen.contains dep do pending := dep :: pending
  let ordered := decls.qsort fun a b => Name.lt a.1.name b.1.name
  let (rows, arena) := (ordered.mapM fun (info, owner) => describe info owner).run {}
  let data := env.header.moduleData
  unless imports.size == data.size do
    throw <| IO.userError "Module table size mismatch"
  let direct := (imports.zip data).toList.map fun (name, entry) =>
    (name.toString, toJson (entry.imports.map fun i => i.module.toString).toList.eraseDups)
  return Json.mkObj [
    ("direct", Json.mkObj direct),
    ("lean", toJson Lean.versionString),
    ("roots", toJson roots),
    ("modules", toJson (modules.toList.map Name.toString)),
    ("imports", toJson (imports.map Name.toString)),
    ("expressions", Json.arr arena.expressions),
    ("levels", Json.arr arena.levels),
    ("declarations", Json.arr rows)]

end Shaker

def main (args : List String) : IO Unit := do
  let target :: root :: more := args
    | throw <| IO.userError "Usage: lean --run Runtime.lean MODULE ROOT [ROOT ...]"
  -- lean --run has already initialized the project path for this compiler.
  let env ← Lean.importModules #[{module := target.toName}] {}
  IO.println (← Shaker.inspect env (root :: more)).compress

