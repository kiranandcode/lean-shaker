"""Count local imports and critical path length without executing project code."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
from pathlib import Path
import subprocess
from time import monotonic

def census(root, entry, lean, jobs):
    start = monotonic()
    files = sorted(root.rglob('*.lean'))
    if not files or jobs < 1:
        raise ValueError("No files or invalid worker count")
    index = {str(f): '.'.join(f.relative_to(root).with_suffix('').parts) for f in files}
    if len(set(index.values())) != len(files) or entry not in index.values():
        raise ValueError("Ambiguous paths or missing entry module")

    def scan(batch):
        adapter = Path(__file__).with_name('Headers.lean').resolve()
        proc = subprocess.run([lean, '-j1', '--run', adapter, *batch], text=True, capture_output=True)
        if proc.returncode:
            raise ValueError((proc.stdout + proc.stderr)[-1200:])
        result = proc.stdout
        return [json.loads(line) for line in result.splitlines()]

    # Bound the argument list as well as the number of compiler processes.
    batches = max(jobs, (len(files) + 999) // 1000)
    chunks = [files[i::batches] for i in range(min(batches, len(files)))]
    graph = {}
    with ThreadPoolExecutor(jobs) as workers:
        for rows in workers.map(scan, chunks):
            for row in rows:
                graph[index[row['file']]] = set(row['imports'])
    if set(graph) != set(index.values()):
        raise ValueError("Incomplete header scan")
    local = {m: deps & graph.keys() for m, deps in graph.items()}
    depth = {}
    for m in TopologicalSorter(local).static_order():
        depth[m] = 1 + max((depth[d] for d in local[m]), default=0)
    seen, todo = set(), [entry]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(local[name] - seen)
    return dict(files=len(files), entry=entry, reachable=len(seen),
                localEdges=sum(len(local[m]) for m in seen),
                external=len(set().union(*(graph[m] for m in seen)) - graph.keys()),
                longestPathModules=depth[entry], jobs=jobs, seconds=round(monotonic()-start, 3))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('entry')
    parser.add_argument('--lean', default='lean')
    parser.add_argument('-j', type=int, default=1)
    args = parser.parse_args()
    print(json.dumps(census(args.root.resolve(), args.entry, args.lean, args.j)))
