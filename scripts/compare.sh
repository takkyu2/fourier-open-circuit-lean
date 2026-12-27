#!/usr/bin/env bash
# Compare independently exported solutions with the standard Linux sandbox.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
[[ $(uname -s) == Linux ]] || { echo 'Run the checks on Linux with bubblewrap' >&2; exit 2; }
export PATH="/opt/palomar/bin:$HOME/.elan/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH LEAN_STACK_SIZE_KB
export GIT_CONFIG_GLOBAL=/dev/null
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
mkdir -p .lake/audit
work=$(mktemp -d "$PWD/.lake/audit/compare.XXXXXXXX")
echo "Comparator logs in $work"
config="$work/config.json"
trap 'if [[ -f $config ]]; then unlink "$config"; fi' EXIT
kernel=$(command -v con-ron)
command -v bwrap >/dev/null
python3 -B - "$config" "$kernel" <<'PY'
import json
from pathlib import Path
import sys

sys.path.insert(0, "scripts")
from sources import CONFIG, goals, read, require, sha

cfg = json.loads(read(CONFIG))
require(cfg["theorem_names"] == goals(), "Comparison targets changed")
checker = Path(sys.argv[2]).resolve(strict=True)
digest = sha(checker)
require(digest == "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de",
        "Unexpected Palomar con-ron binary for Lean 4.36.0")
cfg["external_kernels"] = {"con-ron": [str(checker), "--jobs=2", "--verified"]}
with open(sys.argv[1], "x", encoding="utf-8") as out:
    json.dump(cfg, out)
print(f"con-ron SHA-256 {digest}, arguments --jobs=2 --verified")
PY
lake comparator --config "$config" 2>&1 | tee "$work/comparator.log"
grep -E '^(Running .+ kernel on solution|.+ kernel accepts the solution)$' \
    "$work/comparator.log" > "$work/kernels.out"
cmp docs/verification/kernels.out "$work/kernels.out"
echo 'Matched docs/verification/kernels.out'
