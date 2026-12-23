# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Build log](verification/build.log) ·
[Comparator log](verification/comparator.log) ·
[Checker timestamps](verification/checker.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the local verification executed on the standalone
repository on 2026-12-22 UTC (`21:26:51` to `21:43:22` UTC) on an arm64 macOS
host. A single clean two-worker build and declaration audit
([`scripts/verify.sh`](../scripts/verify.sh)) was followed immediately by a
dual-kernel export comparison ([`scripts/compare.sh`](../scripts/compare.sh)),
with each Lean worker restricted to a single thread. Subsequent refinements were
confined to synchronizing the title, abstract, and proof-guide exposition in
[`formalization.yaml`](../formalization.yaml), [`CITATION.cff`](../CITATION.cff),
[`README.md`](../README.md), and [`docs/Proof.md`](Proof.md) and refreshing
[docs/verification/sources.sha256](verification/sources.sha256) and
[docs/verification/registry.log](verification/registry.log), leaving all 26 Lean
source files (`Lean SHA256`) byte-for-byte unchanged.

## Observed timings and resource usage

| Stage | Elapsed time | Outcome |
| --- | ---: | --- |
| Cached Mathlib preflight | 21.37 s | All 18,249 jobs up to date |
| Independent `Challenge` build | 28.53 s | Expected `sorry` warnings only at the 14 statement slots |
| `Solution` and all 22 `Kitaev/` modules | 317.08 s | 23 modules built, 0 warnings |
| Module, declaration, and interface audit | 138.92 s | All 44 model definitions and 14 targets match |
| `VERIFY_JOBS=2 ./scripts/verify.sh` (total) | 530.95 s | Exit status 0; peak RSS 3,922,771,968 bytes |
| `./scripts/compare.sh` (total) | 460.05 s | Exit status 0; peak RSS 4,655,104,000 bytes; accepted by `con-ron` and Lean |
| Combined local verification | 991.00 s | 16.52 minutes total |

The first four rows are sub-stages inside `scripts/verify.sh`. Elapsed wall
times and maximum resident set sizes (RSS) are reported by macOS
`/usr/bin/time -l`; peak RSS measures a single-process high-water mark rather
than the simultaneous sum across concurrent workers or a Linux cgroup limit.

The `con-ron --jobs=2 --verified` replay took approximately **61.11 seconds**
between the start and acceptance markers recorded in
[docs/verification/checker.log](verification/checker.log) (measured by line
receipt timestamps and a monotonic clock from comparator launch, which may
include output buffering). The total wall time of `scripts/compare.sh` includes
dependency resolution, environment export for both `Challenge` and `Solution`,
and full checking by both `con-ron` and Lean's default kernel.

## Scope of local checks

1. **Static source and metadata audit.**
   [`scripts/check.py`](../scripts/check.py) checks the Lean toolchain and
   Mathlib revision pins, canonical Apache-2.0 license text,
   [`formalization.yaml`](../formalization.yaml) and
   [`CITATION.cff`](../CITATION.cff) consistency,
   [`comparator.json`](../comparator.json) exactness, file-size and line-count
   limits, `module` headers, prohibited tokens (`sorry`, `axiom`,
   `native_decide`, `unsafe`, `partial`, `implemented_by`, etc.) outside the
   fourteen intentional placeholders in `Challenge.lean`, verbatim agreement of
   the 44 model definitions between `Challenge.lean` and `Kitaev/Model.lean`,
   and the acyclicity and width ($\le 2$) of the solution import DAG. The
   recorded manifest [docs/verification/sources.sha256](verification/sources.sha256)
   covers all 37 verification inputs (26 Lean files plus 11 support, metadata,
   workflow, and script files). Documentation and log updates do not alter this
   fingerprint.
2. **Single clean build.**
   After confirming that all nine pinned dependency repositories under
   `.lake/packages` are clean and that Mathlib's cache is up to date,
   `scripts/verify.sh` builds `Challenge` and then `Solution` from an empty
   project `.lake/build` directory. `Challenge` is absent from the transitive
   import closure of `Solution`. Because every triple of distinct modules in the
   23-module solution graph contains a dependency pair, at most two project
   modules elaborate concurrently.
3. **Axiom audit and independent restatement.**
   `scripts/verify.sh` checks [`Axioms.lean`](../Axioms.lean) in parallel with a
   generated file that copies the 44 model definitions and 14 theorem statements
   from `Challenge.lean` into a fresh namespace `Restated` and proves each by
   applying the corresponding theorem from `Solution.lean`. All 14 public
   targets and all 14 restated targets depend exclusively on
   `[propext, Classical.choice, Quot.sound]`.
4. **Full local declaration and interface audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same Mathlib import
   state and traverses every local kernel declaration. It audited all 4,351
   declarations in `Solution` (3,446 theorems and 705 definitions) and all 52
   non-placeholder declarations in `Challenge` (44 definitions and 8 Lean-generated
   auxiliary theorems), verifying body-for-body equality of all 44 model
   definitions and exact type and dependency agreement for all 14 targets via
   `Lake.Check.compareAt` and `Lake.Check.checkAxioms`.
5. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) confirms that the committed
   [`comparator.json`](../comparator.json) contains no `external_kernels` key,
   writes a temporary configuration enabling only `con-ron --jobs=2 --verified`,
   and invokes `lake comparator`. `con-ron` accepted all 76,193 exported
   declarations (including transitive Mathlib and Lean core dependencies, plus
   30 internal `Lean.Syntax` records folded in-process by `con-ron`), followed
   by acceptance from Lean's default kernel (`Your solution is okay!`). The
   temporary configuration file is removed on exit.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Operating system | macOS 27.2.1 (`26B131`), arm64 |
| Host hardware | 10 logical CPUs, 24 GiB RAM |
| Python | 3.12.3 |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary SHA-256 | `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3` |
| `Lean SHA256` (26 Lean files) | `d8adb8f6db8b7a699215a2b62758266102c3f03ae7ff166b199e77da6778fbda` |
| `Inputs SHA256` (37 verification inputs) | `f887a1e799044b1bc099b46b4fc6290c18da7fc91d0a89e27996a4bbbed9ef94` |
| Lean source inventory | 26 files, every file starting with `module`, longest file 1,686 physical lines |
| `Challenge.lean` | 299 physical lines, 16,636 bytes; sole import `public import Mathlib` |

All nine packages pinned in [`lake-manifest.json`](../lake-manifest.json) were
verified to match their exact Git commits with no tracked modifications and no
untracked `.lean` files. The only `sorry` placeholders anywhere in the project
are the fourteen intentional target slots in `Challenge.lean`, which produce the
fourteen expected warnings echoed by both the clean build and Lake Comparator.

## Reproducing the verification

Start from a clean checkout of this repository with Git, Bash, `elan`, and
Python 3.9 or newer installed, and run all commands from the repository root.
Fetching the Mathlib cache is a one-time preparation step excluded from the
timed runs above; `scripts/verify.sh` aborts before building if any dependency
cache is missing or stale.

```bash
python3 -B scripts/check.py --manifest
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 /usr/bin/time -l ./scripts/verify.sh
/usr/bin/time -l ./scripts/compare.sh
```

On Linux, omit `/usr/bin/time -l` (or use `/usr/bin/time -v`). The offline
command `python3 -B scripts/check.py --manifest` checks all 37 Lean and support
file digests against [docs/verification/sources.sha256](verification/sources.sha256)
without invoking Lean.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
at commit `44e9b92236abf993fa0e97c7d01046bd661a8d61`, we ran its
[metadata validator](https://github.com/PalomarRegistry/PalomarSubmission/blob/44e9b92236abf993fa0e97c7d01046bd661a8d61/scripts/submission_contract.py#L1080),
[source inspector](https://github.com/PalomarRegistry/PalomarSubmission/blob/44e9b92236abf993fa0e97c7d01046bd661a8d61/scripts/source_requirements.py),
and
[comparator and manifest checks](https://github.com/PalomarRegistry/PalomarSubmission/blob/44e9b92236abf993fa0e97c7d01046bd661a8d61/scripts/verify_submission.py#L1442)
locally against this standalone repository. As recorded in
[docs/verification/registry.log](verification/registry.log), all static checks
passed: `v0.4` metadata (`original`, `substantive-development`), ORCID checksum
extraction, arXiv and MSC2020 classifications, 14 targets with 3 permitted
axioms and no `external_kernels`, verbatim Apache-2.0 `LICENSE` matching
`CITATION.cff` and `formalization.yaml`, 9 pinned packages, and 26 `module`
Lean files with `Challenge.lean` importing only `Mathlib` within both the
1,000-line / 100 KiB hard cap and the 300-line / 32 KiB preferred bound.

<details>
<summary>Reproducing the PalomarSubmission static check</summary>

Set `PALOMAR` to a local checkout of `PalomarRegistry/PalomarSubmission` at
commit `44e9b92236abf993fa0e97c7d01046bd661a8d61` with Python 3.11+ and PyYAML
installed, and run from the repository root:

```bash
python3 -B - <<'PY'
import hashlib, json, os, subprocess, sys
from pathlib import Path
root = Path.cwd()
pal = Path(os.environ["PALOMAR"]).resolve()
sys.path.insert(0, str(pal))
import yaml
from scripts import submission_contract as sc, source_requirements as sr, verify_submission as vs
rev = subprocess.check_output(["git", "-C", str(pal), "rev-parse", "HEAD"], text=True).strip()
assert rev == "44e9b92236abf993fa0e97c7d01046bd661a8d61"
assert vs.ROOT == pal
print("PalomarSubmission", rev, "PyYAML", yaml.__version__)
m = sc.load_formalization_metadata(root / "formalization.yaml")
p = sc.normalized_provenance(m)
print(m["version"], p["result_origin"], p["repository_role"], m["classification"])
assert sc.declared_orcids(m, p) == ["0009-0002-7439-7066"]
c = vs.load_comparator_config(root / "comparator.json")
assert c["theorem_names"] == m["alignment"]["targets"] and "external_kernels" not in c
print(len(c["theorem_names"]), "targets and", len(c["permitted_axioms"]), "axioms")
lic = vs.repository_license_file(root)
cff = yaml.safe_load((root / "CITATION.cff").read_text())
assert lic.name == "LICENSE" and cff["license"] == m["project"]["license"] == "Apache-2.0"
print(lic.name, hashlib.sha256(lic.read_bytes()).hexdigest())
t = (root / "lean-toolchain").read_text().strip()
rc = json.loads((pal / "checker-revisions.json").read_text())["checkers"][t]
print("Lean", vs.supported_toolchain(t), "Registry con-ron", rc["release_tag"])
deps = vs.manifest_packages(root)
mathlib, = [d for d in deps if d["name"] == "mathlib"]
assert vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"]
print(len(deps), "pinned packages", mathlib["repository"], mathlib["revision"])
e, issues = sr.inspect_lean_sources(root)
assert not issues, issues
files = sr.lean_source_files(root)
rows = json.loads(subprocess.check_output(["lean", "-j1", "--deps-json", *files]))["imports"]
headers = {f: vs.parse_lean_header(json.dumps({"imports": [row]}))
           for f, row in zip(files, rows, strict=True)}
assert all(h.is_module for h in headers.values())
q = root / "Challenge.lean"
assert headers[q].imports == ("Mathlib",)
assert q.stat().st_size <= vs.MAX_CHALLENGE_BYTES
assert sr.physical_lines(q.read_text()) <= vs.MAX_CHALLENGE_LINES
print(e["files_checked"], "Lean modules. Challenge imports", *headers[q].imports)
print("Static checks passed.")
PY
```

</details>

## Platform differences and limitations

On Linux, Lake Comparator isolates builds using `bubblewrap` and unprivileged
Linux user namespaces. On macOS, where Linux namespaces are unavailable,
[`scripts/compare.sh`](../scripts/compare.sh) wraps the entire process tree in
macOS Seatbelt (`sandbox-exec`) with a fresh temporary `HOME`, disabled network
access, and writes restricted to `.lake/`, the temporary directory, and
`/dev/null`, passing `--inadvisably-no-sandbox` to Lake (which prints the
`WARNING: Sandbox disabled` line at the top of
[comparator.log](verification/comparator.log)). Local scripts should only be
executed on trusted checkouts.

The pinned Palomar
[checker table](https://github.com/PalomarRegistry/PalomarSubmission/blob/44e9b92236abf993fa0e97c7d01046bd661a8d61/checker-revisions.json#L52-L59)
pairs Lean 4.36.0 with a `con-ron` build tagged `v4.37.0-rc2`, whereas the
local run used the `con-ron` binary bundled with Lean 4.36.0. Hosted Linux
GitHub Actions execution (e.g., on `palomar-standard-v1` or
`palomar-namespace-16x32-v1`), live ORCID lookup, Verso HTML rendering, Palomar
Registry acceptance, and independent peer review are outside the scope of this
local verification record.
