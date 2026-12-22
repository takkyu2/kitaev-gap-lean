#!/usr/bin/env bash
# Run the installed Lean kernel and the verified con-ron checker.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
root=$(pwd -P)
prefix=$(lean --print-prefix)
[[ -x "$prefix/bin/con-ron" ]] || { echo 'Missing con-ron in Lean toolchain' >&2; exit 2; }
mkdir -p .lake/audit
temp=$(mktemp -d "$root/.lake/audit/comparator.XXXXXXXX")
config="$temp/config.json"
trap 'rm -f -- "$config"; rmdir "$temp" 2>/dev/null || true' EXIT

python3 -B - "$config" "$prefix/bin/con-ron" <<'PY'
import json
from pathlib import Path
import sys

cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
expected = dict(challenge_module="Challenge", solution_module="Solution",
                theorem_names=["Kitaev.model_faithfulness", "Kitaev.nonvacuity",
                               "Kitaev.flux_conservation_iff", "Kitaev.reference_band",
                               "Kitaev.dimer_reduction", "Kitaev.signed_flux_cost",
                               "Kitaev.kitaev_finite", "Kitaev.kitaev_stability",
                               "Kitaev.quantitative_stability", "Kitaev.theorem_A_strong",
                               "Kitaev.theorem_E_strong", "Kitaev.theorem_A", "Kitaev.theorem_E",
                               "Kitaev.topological_path"],
                permitted_axioms=["propext", "Classical.choice", "Quot.sound"])
if cfg != expected:
    raise SystemExit("Unexpected submitted configuration")
cfg["external_kernels"] = {"con-ron": [sys.argv[2], "--jobs=2", "--verified"]}
with open(sys.argv[1], "x", encoding="utf-8") as f:
    json.dump(cfg, f, indent=2)
print("Local external checker: con-ron --jobs=2 --verified", flush=True)
PY

# Lake 4.36.0 uses Linux namespaces. On Darwin, restrict the entire process tree
# with Seatbelt using a fresh temporary home directory and no network access.
if [[ $(uname -s) == Darwin ]]; then
  profile='(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write* (subpath (param "OUTPUT")) (subpath (param "TMP")) (literal "/dev/null"))
(deny file-read-data (subpath (param "PRIVATE")))
(allow file-read-data (subpath (param "PROJECT")) (subpath (param "TOOLCHAIN")))'
  /usr/bin/sandbox-exec -D "OUTPUT=$root/.lake" -D "TMP=$temp" -D "PRIVATE=$HOME" \
    -D "TOOLCHAIN=$prefix" -D "PROJECT=$root" -p "$profile" \
    /usr/bin/env -i "PATH=$prefix/bin:/usr/bin:/bin:/usr/sbin:/sbin" "HOME=$temp" "TMPDIR=$temp/" \
    LEAN_IMPORT_WORKERS=1 LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
    VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 \
    PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C \
    lake comparator --config "$config" --inadvisably-no-sandbox
else
  lake comparator --config "$config"
fi
