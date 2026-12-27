#!/usr/bin/env bash
# Clean checks and the required comparison. A single invocation performs one pass.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/verify.sh' >&2; exit 2; }
[[ $(uname -s) == Linux ]] || { echo 'Run the checks on Linux with bubblewrap' >&2; exit 2; }
export PATH="/opt/palomar/bin:$HOME/.elan/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH LEAN_STACK_SIZE_KB
export GIT_CONFIG_GLOBAL=/dev/null
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
export JOBS=${VERIFY_JOBS:-2}
[[ $JOBS =~ ^[1-4]$ ]] || { echo 'Expected VERIFY_JOBS in 1..4' >&2; exit 2; }
mkdir -p .lake/audit
work=$(mktemp -d "$PWD/.lake/audit/verify.XXXXXXXX")
echo "Verification logs in $work"
echo "Parallel workers $JOBS"
python3 -B scripts/check.py "$work"
scripts/compare.sh
sha256sum --status -c docs/verification/sources.sha256
echo 'Clean build, source inventory, declaration checks and both kernels passed'
