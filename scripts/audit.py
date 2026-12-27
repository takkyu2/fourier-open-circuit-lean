"""Static audit of the import closure, public statements and declaration sources."""

from pathlib import Path
import re

from sources import CHECKSUM, read, require, sha


def imports(files, names):
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Wrong Lean pin")
    require(sha(Path("LICENSE")) == CHECKSUM, "Wrong Apache license")
    specs = Path("Challenge.lean")
    sol = Path("Solution.lean")
    inv = Path("scripts/Inventory.lean")
    driver = Path("scripts/Interface.lean")
    graph = {}
    for path in files:
        if path.suffix != ".lean":
            continue
        code = read(path)
        lines = code.count("\n")
        require(code.startswith("module\n") and code.endswith("\n"), path)
        require(lines <= 10_000, path)
        if path in (specs, sol):
            body = code.split("namespace Main\n", 1)[1]
            ids = re.findall(r"^theorem (\w+) ", body, re.M)
            require(["PureHeat.Main." + n for n in ids] == names, path)
        if path == specs:
            require(lines <= 1000 and path.stat().st_size <= 102400, path)
            require(code.count(":= by sorry") == len(names), "Unexpected slots")
            code = code.replace(":= by sorry", "")
        blocked = r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe)\b"
        require(not re.search(blocked, code), f"Forbidden token in {path}")
        if path == driver:
            continue
        if path == inv:
            graph[path] = set()
            continue
        require(path in (specs, sol) or path.parent == Path("Heat"), path)
        rows = re.findall(r"^(?:public )?(?:meta )?import .+$", code, re.M)
        require(rows and all(re.fullmatch(r"public import (Mathlib|Heat\.\w+)", s)
                             for s in rows), f"Unexpected imports in {path}")
        if path == specs:
            require(rows == ["public import Mathlib"], path)
        graph[path] = {Path(line.split()[2].replace(".", "/") + ".lean")
                       for line in rows if line != "public import Mathlib"}
    require({specs, sol, inv} <= set(graph) and driver in files, "Missing roots")
    seen = set()
    todo = [sol]
    while todo:
        path = todo.pop()
        if path not in seen:
            seen.add(path)
            todo.extend(graph[path])
    require(seen == set(graph) - {specs, inv}, f"Unused or missing proof modules {set(graph) - seen}")
    return graph, sorted(".".join(p.with_suffix("").parts) for p in seen)
