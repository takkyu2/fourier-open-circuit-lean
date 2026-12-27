#!/usr/bin/env python3
"""Check pinned inputs offline (--manifest) or run the clean build and proof reports."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import imports
from clean import invoke, schedule
from sources import CONFIG, INPUTS, ROOT, VM_INPUTS, compare, goals, inventory, manifest, read, require, sha


def isolate(lib):
    lib.mkdir()
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True)
    roots = [Path(p).resolve() for p in path.strip().split(os.pathsep) if p]
    roots = [p for p in roots if p != ROOT / ".lake/build/lib/lean"]
    for p in roots:
        for item in ("Heat", "Solution.olean", "Challenge.olean", "scripts/Inventory.olean"):
            require(not (p / item).exists(), f"Project shadowing in {p}")
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [lib, *roots]))


def check_vm_unchanged():
    """Verify all mathematical Lean files and pinned configs match the VM-verified snapshot."""
    vm_lines = read(VM_INPUTS).splitlines()
    checked = 0
    for line in vm_lines:
        digest, rel = line.split("  ", 1)
        p = Path(rel)
        if p.suffix == ".lean" and rel != "scripts/Inventory.lean":
            require(sha(p) == digest, f"Lean file changed from VM build: {rel}")
            checked += 1
        elif rel in ("LICENSE", "comparator.json", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            require(sha(p) == digest, f"Pinned config changed from VM build: {rel}")
            checked += 1
    require(checked == 622, f"Expected 622 unchanged VM files, checked {checked}")


def manifest_only():
    files = inventory()
    names = goals()
    graph, modules = imports(files, names)
    text = manifest(files)
    require(read(INPUTS) == text, f"Manifest mismatch against {INPUTS}")
    check_vm_unchanged()
    lean_lines = [line for line in text.splitlines() if line.endswith(".lean")]
    math_lines = [line for line in lean_lines if not line.split("  ", 1)[1].startswith("scripts/")]
    lean_sha = sha256("".join(l + "\n" for l in lean_lines).encode("utf-8")).hexdigest()
    math_sha = sha256("".join(l + "\n" for l in math_lines).encode("utf-8")).hexdigest()
    inputs_sha = sha256(text.encode("utf-8")).hexdigest()
    total_bytes = sum(p.stat().st_size for p in files)
    print(f"Manifest OK: {len(files)} files, {total_bytes} bytes ({total_bytes / 1024**2:.2f} MiB)")
    print(f"Targets: {len(names)} theorems, {len(modules)} solution modules, {len(lean_lines)} Lean files")
    print(f"Math Lean SHA256 (616 files, unchanged from VM): {math_sha}")
    print(f"Lean SHA256 ({len(lean_lines)} files): {lean_sha}")
    print(f"Inputs SHA256 ({len(text.splitlines())} inputs): {inputs_sha}")


def main(work):
    jobs = int(os.environ["JOBS"])
    require(1 <= jobs <= 4, "Expected 1 to 4 jobs")
    files = inventory()
    names = goals()
    graph, modules = imports(files, names)
    inputs = work / "inputs.sha256"
    inputs.write_text(manifest(files), encoding="utf-8")
    compare(inputs, INPUTS)
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("4.36.0," in version, version)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    library = prefix / "lib/lean/libLake_shared.so"
    isolate(work / "lib")
    mods = work / "modules.txt"
    mods.write_text("".join(m + "\n" for m in modules))
    source = work / "Axioms.lean"
    source.write_text("module\n\nimport Solution\n\n" +
                      "".join(f"#print axioms {n}\n" for n in names))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        out = work / "clean.out"
        out.write_text(schedule(graph, pool, jobs, work))
        compare(out, "docs/verification/clean.out")
        driver = work / "lib/scripts/Interface.olean"
        audit = [f"--load-dynlib={library}", "-o", driver, "--run",
                 "scripts/Interface.lean", CONFIG, mods]
        tests = {"axioms": [source], "interface": audit}
        running = {k: pool.submit(invoke, args, work / f"{k}.out") for k, args in tests.items()}
        for key, task in running.items():
            task.result()
            compare(work / f"{key}.out", f"docs/verification/{key}.out")
    require(manifest(inventory()) == inputs.read_text(), "Inputs changed during verification")
    print(f"Verified {len(names)} targets and {len(modules)} solution modules", flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] == "--manifest":
        manifest_only()
    elif len(sys.argv) == 2:
        main(Path(sys.argv[1]).resolve())
    else:
        raise SystemExit("usage: python3 -B scripts/check.py (--manifest | <workdir>)")
