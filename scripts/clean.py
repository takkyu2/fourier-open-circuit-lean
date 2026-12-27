"""One topological build, one private log per module, deterministic assembly."""

from concurrent.futures import FIRST_COMPLETED, wait
from heapq import heappop, heappush
from pathlib import Path
import subprocess

from sources import LEAN, read, require


def invoke(args, log):
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("xb") as output:
        p = subprocess.run([*LEAN, *args], stdin=subprocess.DEVNULL,
                           stdout=output, stderr=subprocess.STDOUT)
    require(p.returncode == 0, f"Lean failed in {log}\n{read(log)}")
    return read(log)


def schedule(graph, pool, jobs, work):
    # Put long dependency chains first. Output order is independent of timing.
    ready = []
    children = {k: [] for k in graph}
    remaining = {k: len(v) for k, v in graph.items()}
    for k, deps in graph.items():
        for d in deps:
            children[d].append(k)
    order = []
    todo = set(graph)
    while todo:
        stage = sorted(k for k in todo if not graph[k].intersection(todo))
        require(stage, "Import cycle")
        order.extend(stage)
        todo.difference_update(stage)
    rank = {}
    for k in reversed(order):
        rank[k] = 1 + max((rank[c] for c in children[k]), default=0)
        if remaining[k] == 0:
            heappush(ready, (-rank[k], k))
    print(f"{len(order)} modules, longest chain {max(rank.values())}", flush=True)
    running = {}
    finished = {}
    while running or ready:
        while ready and len(running) < jobs:
            _, name = heappop(ready)
            obj = (work / "lib" / name).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            log = (work / "logs" / name).with_suffix(".out")
            running[pool.submit(invoke, ["-o", obj, name], log)] = name
        done, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in sorted(done, key=running.get):
            name = running.pop(task)
            finished[name] = task.result()
            if name != Path("Challenge.lean"):
                require(not finished[name], f"Unexpected output for {name}\n{finished[name]}")
            for c in children[name]:
                remaining[c] -= 1
                if not remaining[c]:
                    heappush(ready, (-rank[c], c))
            if len(finished) % 20 == 0:
                print(f"{len(finished)}/{len(order)}", flush=True)
    require(len(finished) == len(order), "Incomplete build")
    return "".join(f"[{p}]\n{finished[p]}" for p in order)
