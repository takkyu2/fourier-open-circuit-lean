"""Reproducible source inventory, metadata validation, and targets for the heat lattice."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path.cwd().resolve()
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
CONFIG = Path("comparator.json")
INPUTS = Path("docs/verification/sources.sha256")
VM_INPUTS = Path("docs/verification/vm-inputs.sha256")
LEAN = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]
CHECKSUM = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
PERSON = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def load_json_unique(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"Duplicate key in {path}: {key}")
            out[key] = value
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def inventory():
    files = []
    for directory, folders, names in os.walk("."):
        folders[:] = sorted(d for d in folders if d not in (".git", ".lake", "__pycache__"))
        for name in folders + names:
            path = Path(directory) / name
            require(not path.is_symlink(), f"Unexpected link {path}")
        for name in sorted(names):
            if name in (".DS_Store",):
                continue
            files.append(Path(directory) / name)
    require(sum(p.stat().st_size for p in files) <= 500 * 1024**2, "Source checkout too large")
    return sorted(files, key=str)


def manifest(files):
    watched = {".lean", ".toml", ".sh", ".py", ".json", ".yaml", ".cff", ".yml"}
    paths = [
        p for p in files
        if not (len(p.parts) >= 2 and p.parts[0] == "docs" and p.parts[1] == "verification")
        and (p.suffix in watched or str(p) in (".gitignore", "lean-toolchain", "LICENSE"))
    ]
    return "".join(f"{sha(p)}  {p}\n" for p in paths)


def compare(output, expected):
    subprocess.run(["cmp", str(expected), str(output)], check=True)
    print(f"Matched {expected}", flush=True)


def goals():
    cfg = load_json_unique(CONFIG)
    names = cfg["theorem_names"]
    require(
        cfg == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=names,
            permitted_axioms=AXIOMS,
        ),
        "Comparator config mismatch (must omit external_kernels and match schema)",
    )
    require(names and len(set(names)) == len(names), "Empty or repeated targets")
    require(all(re.fullmatch(r"PureHeat\.Main\.[a-z_]+", n) for n in names), "Target names")
    meta = load_json_unique("formalization.yaml")
    require(meta["version"] == "v0.4", "Unexpected metadata version")
    project = meta["project"]
    require(
        project["license"] == "Apache-2.0"
        and project["authors"] == [PERSON]
        and project["responsible_maintainers"] == [PERSON["name"]],
        "Unexpected project metadata",
    )
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    require(
        meta["status"]["sorry_count"] == 0
        and meta["status"]["sorry_in_definitions"] == 0
        and meta["status"]["axioms"] == AXIOMS,
        "Proof status metadata mismatch",
    )
    declared = [item["declaration"] for item in meta["status"]["main_results"]]
    require(declared == meta["alignment"]["targets"] == names, "Target inventory mismatch")
    for item in meta["status"]["main_results"]:
        require(
            item["file"] == "Solution.lean"
            and item["sorry_count"] == 0
            and item["axioms"] == AXIOMS
            and item["comparator_config"] == "comparator.json"
            and item["literature_dependencies"] == [],
            f"Result metadata mismatch for {item['declaration']}",
        )
    for src in meta["sources"]:
        require(
            isinstance(src.get("authors"), list)
            and src["authors"]
            and all(isinstance(a, dict) and a.get("name") for a in src["authors"]),
            f"Non-object author entry in source {src.get('title')}",
        )
    require(meta["review"]["status"] == "self-assessed", "Unexpected review status")
    cff = read("CITATION.cff")
    require(f'title: "{project["name"]} (Lean 4 Formalization)"' in cff, "CITATION.cff title mismatch")
    require('repository-code: "https://github.com/takkyu2/fourier-open-circuit-lean"' in cff, "CITATION.cff repo mismatch")
    require("license: Apache-2.0" in cff, "CITATION.cff license mismatch")
    return names
