#!/usr/bin/env python3
"""Check the public sources, build once with Lake, and audit both interfaces."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
AX = ["propext", "Classical.choice", "Quot.sound"]
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PERSON = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")
# Explicit arguments of each theorem, in the order of the independent statement.
ARGUMENTS = {
    "model_faithfulness": "K J h L hL",
    "nonvacuity": "ρ ε hr hr' he",
    "flux_conservation_iff": "K J h L hL r",
    "reference_band": "L hL hl a b hb ha",
    "dimer_reduction": "L hL",
    "signed_flux_cost": "L u w x y ht",
    "kitaev_finite": "ρ hr hr'",
    "kitaev_stability": "ρ hr hr'",
    "quantitative_stability": "ρ hr hr'",
    "theorem_A_strong": "",
    "theorem_E_strong": "ρ hr hr'",
    "theorem_A": "",
    "theorem_E": "ρ hr hr'",
    "topological_path": "ρ hr hr'",
}
TARGETS = ["Kitaev." + name for name in ARGUMENTS]
CHECKS = [Path("Axioms.lean"), Path("scripts/Interface.lean")]
SUPPORT = list(map(Path, (
    ".github/workflows/palomar-preflight.yml", "CITATION.cff", "LICENSE",
    "lean-toolchain", "lake-manifest.json", "lakefile.toml",
    "formalization.yaml", "comparator.json", "scripts/check.py", "scripts/verify.sh",
    "scripts/compare.sh")))
BAN = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
                 r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|partial|"
                 r"set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b")
COMPILED = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}
PINNED = {
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "lakefile.toml": "0630b056a675e6e19a5d000b9bd0086f432d13ca5d073da77260766af3876980",
    "lake-manifest.json": "c50d0347eda0ed231c2fed93930da3e4190103e904252dea4d7b168f6a23d18a",
}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(files):
    return "".join(f"{digest(p.read_bytes())}  {p.as_posix()}\n"
                   for p in sorted(files, key=lambda p: p.as_posix()))


def load(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"Duplicate JSON key in {path}")
        return obj
    return json.loads(read(path), object_pairs_hook=unique)


def metadata():
    cfg = load("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=AX), "Unexpected comparator config")
    meta = load("formalization.yaml")  # JSON subset of YAML, no external parser required
    project = meta["project"]
    require(meta["version"] == "v0.4" and project["license"] == "Apache-2.0"
            and project["authors"] == [PERSON]
            and project["responsible_maintainers"] == [PERSON["name"]]
            and 0 < len(project["name"]) <= 300 and 0 < len(project["description"]) <= 10000,
            "Unexpected project metadata")
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    proof, *references = meta["sources"]
    require(proof["title"] == project["name"] and proof["authors"] == [PERSON]
            and proof["type"] == "original-proof" and proof["relationship"] == "other"
            and proof.get("note"), "Unexpected proof provenance")
    require(len(references) == 1 and all(
        ref["relationship"] == "background" and ref["type"] == "paper"
        and ref["title"] and ref["location"] and ref["authors"]
        and all(isinstance(a, str) and a.strip() for a in ref["authors"])
        for ref in references), "Unexpected background references")
    methods = meta["automation"]["methods"]
    require(meta["classification"] == dict(arxiv=["math-ph", "cond-mat.str-el"],
                                           msc2020=["82B10", "82B20"])
            and len(methods) == 1 and methods[0].get("method") == "agent"
            and methods[0].get("framework") == "OpenAI Codex"
            and methods[0].get("tool_setup") and methods[0].get("prompting_notes")
            and meta["review"]["status"] == "self-assessed" and meta["fidelity"]["divergences"],
            "Unexpected classification, automation, or review metadata")
    require(meta["related_formalizations"] == [], "Unexpected related_formalizations entry")
    status = meta["status"]
    require(meta["alignment"] == {"targets": TARGETS} and
            status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX
            and status["main_results"] == [
                dict(declaration=n, file="Solution.lean", sorry_count=0, axioms=AX,
                     comparator_config="comparator.json", literature_dependencies=[])
                for n in TARGETS], "Result metadata does not match the public interface")
    cff = read("CITATION.cff")
    require(f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
            and 'affiliation: "Sakana AI"' in cff
            and 'repository-code: "https://github.com/takkyu2/kitaev-gap-lean"' in cff
            and 'license: Apache-2.0' in cff
            and f'https://orcid.org/{PERSON["orcid"]}' in cff, "Citation metadata mismatch")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    for name, expected in PINNED.items():
        require(digest(Path(name).read_bytes()) == expected, f"Unexpected {name}")


def files():
    for folder, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git"))
        for d in dirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(names):
            if name == ".git":
                continue
            p = Path(folder, name)
            require(p.is_file() and not p.is_symlink() and p.suffix not in COMPILED,
                    f"Unexpected file type at {p}")
            require(not p.read_bytes().startswith(b"version https://git-lfs.github.com/spec/v1"),
                    f"LFS pointer at {p}")
            yield p


def statements():
    spec = read("Challenge.lean")
    sol = read("Solution.lean")
    signatures = re.findall(r"^theorem [^\n]+.*? := by(?= sorry$)", spec, re.M | re.S)
    require(len(signatures) == len(ARGUMENTS) == spec.count("sorry"), "Wrong slot count")
    require(re.findall(r"^theorem (\w+)", spec, re.M) == list(ARGUMENTS)
            == re.findall(r"^theorem (\w+)", sol, re.M), "Check the public theorem inventory")
    for name, statement in zip(ARGUMENTS, signatures):
        require(statement.startswith("theorem " + name + " ") and sol.count(statement + "\n") == 1,
                f"Check the exact signature of {name}")
        spec = spec.replace(statement + " sorry", statement, 1)
    require(re.findall(r"^#print axioms (\S+)$", read(CHECKS[0]), re.M) == TARGETS,
            "Axioms.lean is not synchronized with the comparison")
    model = read("Kitaev/Model.lean")
    require(model.endswith("\nend Kitaev\n") and spec.startswith(model[:-len("end Kitaev\n")]),
            "Statement and solution model sources differ")
    model = re.findall(r"^(?:def|abbrev) ([^ (]+)", spec, re.M)
    model_check = read(CHECKS[1]).split("  let model := #[")[1].split("]")[0]
    require(len(model) == 44 and model == re.findall(r"Kitaev\.(\w+)", model_check),
            "Update the model equality check")
    return spec


def restate():
    """Construct a separate model in a new namespace and apply the proved theorems at its types."""
    code = read("Challenge.lean").replace("public import Mathlib", "public import Mathlib\npublic import Solution")
    code = code.replace("namespace Kitaev\n", "namespace Restated\n").replace("end Kitaev\n",
                                                                             "end Restated\n")
    for name, args in ARGUMENTS.items():
        code = code.replace(":= by sorry", f":= Kitaev.{name} {args}".rstrip(), 1)
    require("sorry" not in code and "import Challenge" not in code, "Restatement not independent")
    return code + "\nset_option pp.fullNames true\n\n" + "".join(
        f"#print axioms Restated.{name}\n" for name in ARGUMENTS)


def check_graph(graph):
    """Verify that the solution DAG is acyclic and has width at most two."""
    parents = {}
    while len(parents) < len(graph):
        ready = [m for m, prev in graph.items() if m not in parents and prev <= parents.keys()]
        require(ready, "Import cycle or absent module")
        for m in ready:
            parents[m] = graph[m].union(*(parents[x] for x in graph[m]))
    require(parents["Solution"] == graph.keys() - {"Solution"}, "Unreachable proof module")
    for triple in itertools.combinations(graph, 3):
        require(any(b in parents[a] for a, b in itertools.permutations(triple, 2)),
                f"More than two concurrent modules possible at {triple}")


def audit():
    metadata()
    release = set(files())
    total = sum(p.stat().st_size for p in release)
    lean = {p for p in release if p.suffix == ".lean"}
    require(total <= 500 * 2**20 and set(SUPPORT) <= release, "Check the release files")
    extra = release - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), "Unexpected files outside docs")
    require(all(Path(n).stat().st_size <= 2**20 for n in ["lakefile.toml", "comparator.json", "LICENSE"])
            and Path("formalization.yaml").stat().st_size <= 256 * 1024,
            "Check configuration and license sizes")
    challenge = Path("Challenge.lean")
    proof = {Path("Solution.lean"), *Path("Kitaev").glob("*.lean")}
    require(lean == proof | {challenge, *CHECKS} and len(proof) == 23, "Unexpected Lean inventory")
    require(len(read(challenge).splitlines()) <= 300 and challenge.stat().st_size <= 32 * 1024,
            "Independent statement exceeds the preferred size")
    clean_spec = statements()
    graph = {}
    for p in sorted(lean):
        code = read(p)
        require(code.startswith("module\n") and len(code.splitlines()) <= 10000, f"Line limit or header: {p}")
        scan = clean_spec if p == challenge else code
        if p == CHECKS[0]:
            scan = re.sub(r"^#print axioms ", "", scan, flags=re.M)
        hit = BAN.search(scan)
        require(not hit, f"Prohibited token in {p}: {hit and hit[0]}")
        if p in CHECKS:
            continue
        imports = re.findall(r"^(?:public )?import (.+)$", code, re.M)
        if p == challenge:
            require(imports == ["Mathlib"] and code.startswith("module\n\npublic import Mathlib\n"),
                    "The statement may import only Mathlib")
            continue
        require(all(n == "Mathlib" or re.fullmatch(r"Kitaev\.\w+", n) for n in imports),
                f"Unapproved import in {p}")
        mod = ".".join(p.with_suffix("").parts)
        graph[mod] = set(imports) - {"Mathlib"}
    check_graph(graph)
    print(f"Package: {len(release)} files, {total} bytes. Lean: {len(lean)} files, "
          f"maximum {max(len(read(p).splitlines()) for p in lean)} lines.")
    print(f"Challenge: {len(read(challenge).splitlines())} lines, {challenge.stat().st_size} bytes. "
          f"{len(TARGETS)} statement slots, none in proof files.")
    print(f"Solution: {len(graph)} modules, at most two independent modules at a time.")
    rows = manifest(lean | set(SUPPORT))
    print(f"Lean SHA256   {digest(manifest(lean).encode())}")
    print(f"Inputs SHA256 {digest(rows.encode())}", flush=True)
    return graph, rows


def capture(*cmd):
    return subprocess.check_output(cmd, encoding="utf-8").strip()


def pinned():
    version = capture("lean", "--version")
    require("version 4.36.0," in version and LEAN in version, f"Unexpected Lean: {version}")
    print(version)
    print(capture("lake", "--version"))
    deps = load("lake-manifest.json")["packages"]
    require([d["rev"] for d in deps if d["name"] == "mathlib"] == [MATHLIB], "Unexpected Mathlib")
    for d in deps:
        root = Path(".lake/packages", d["name"])
        require(root.is_dir(), f"Fetch pinned dependencies first. Missing {root}")
        git = ("git", "-C", str(root))
        require(capture(*git, "rev-parse", "HEAD") == d["rev"], f"Wrong revision for {root}")
        subprocess.run([*git, "diff", "--quiet", "HEAD", "--"], check=True)
        require(not capture(*git, "ls-files", "--others", "--exclude-standard", "--", "*.lean"),
                f"Untracked Lean source in {root}")
    print(f"All {len(deps)} pinned dependency trees clean. Mathlib {MATHLIB}.", flush=True)


def run(label, args, env=None):
    start = time.monotonic()
    print(f"Starting {label}", flush=True)
    out = []
    with subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env=env, encoding="utf-8") as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            out.append(line)
        rc = proc.wait()
    require(rc == 0, f"{label} failed with code {rc}")
    print(f"Completed {label} in {time.monotonic()-start:.2f} s", flush=True)
    return "".join(out)


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted(m[2].split(", ")) == sorted(AX), "Unexpected axiom report: " + line)
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


def warnings(output, statements=False):
    expected = [i for i, line in enumerate(read("Challenge.lean").splitlines(), 1)
                if line.startswith("theorem ")] if statements else []
    warnings = [line for line in output.splitlines() if "warning:" in line.lower()]
    positions = []
    for line in warnings:
        m = re.search(r"Challenge\.lean:(\d+):\d+: (?:warning: )?declaration uses .sorry.", line)
        require(m, f"Unexpected warning: {line}")
        positions.append(int(m[1]))
    require(sorted(positions) == expected, "Unexpected warnings or missing statement placeholders")


def build(graph, hashes):
    start = time.monotonic()
    threads = "LEAN_NUM_THREADS LEAN_IMPORT_WORKERS OMP_NUM_THREADS OPENBLAS_NUM_THREADS " \
              "MKL_NUM_THREADS VECLIB_MAXIMUM_THREADS BLIS_NUM_THREADS NUMEXPR_NUM_THREADS"
    jobs = os.environ.get("JOBS", "")
    require(all(os.environ.get(t) == "1" for t in threads.split())
            and os.environ.get("PYTHONHASHSEED") == "0"
            and jobs in ("1", "2") and not os.environ.get("LEAN_PATH"),
            "Run via ./scripts/verify.sh (VERIFY_JOBS=1 or 2)")
    workers = int(jobs)
    print(f"Up to {workers} worker(s), one thread per Lean worker, PYTHONHASHSEED=0.")
    pinned()
    # Dependency preparation is separate; fail before building if the Mathlib cache is stale.
    lake = ["lake", "--no-cache", "--no-ansi"]
    run("cached Mathlib preflight", [*lake, "--no-build", "build", "Mathlib"])
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake")).resolve().relative_to(ROOT)
    print(f"Build directory: {work}", flush=True)
    (work / "sources.sha256").write_text(hashes, encoding="utf-8")
    (work / "modules.txt").write_text("".join(m + "\n" for m in sorted(graph)), encoding="utf-8")
    (work / "Restated.lean").write_text(restate(), encoding="utf-8")
    old = Path(".lake/build")
    if old.exists():
        require(not old.is_symlink(), "Unexpected symlink for project build directory")
        old.rename(work / "preexisting")
        print("Preserved previous local artifacts outside the build path.", flush=True)
    warnings(run("Challenge", [*lake, "build", "Challenge"]), statements=True)
    warnings(run("Solution", [*lake, "build", "Solution"]))
    env = os.environ.copy()
    env["LEAN_PATH"] = capture("lake", "env", "printenv", "LEAN_PATH")
    project = (ROOT / ".lake/build/lib/lean").resolve()
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep)]
    for mod in [*graph, "Challenge"]:
        obj = Path(*mod.split(".")).with_suffix(".olean")
        require([p for p in paths if (p / obj).exists()] == [project], f"Missing or shadowed {mod}")
    lean = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]

    def check(path, names):
        result = subprocess.run([*lean, str(path)], env=env, encoding="utf-8",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        require(result.returncode == 0, f"Lean failed on {path}")
        check_axioms(result.stdout, names)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        submitted = [pool.submit(check, CHECKS[0], TARGETS),
                     pool.submit(check, work / "Restated.lean", ["Restated." + n for n in ARGUMENTS])]
        for job in submitted:
            job.result()
    print(f"Checked {len(TARGETS)} public and {len(TARGETS)} independently restated goals.")
    lib = Path(capture("lean", "--print-prefix"), "lib/lean")
    ext = "dylib" if sys.platform == "darwin" else "so"
    out = run("module, declaration and interface audit",
              ["lean", "-j1", f"--load-dynlib={lib}/libLake_shared.{ext}", "--run",
               str(CHECKS[1]), "comparator.json", str(work / "modules.txt")], env)
    warnings(out)
    require(audit() == (graph, hashes), "Inputs changed during the build")
    print(f"All local Lean checks passed in {time.monotonic()-start:.2f} s.", flush=True)


def main():
    args = sys.argv[1:]
    require(args in ([], ["--sources"], ["--manifest"]), "Expected --sources or --manifest")
    graph, rows = audit()
    if args == ["--manifest"]:
        require(read("docs/verification/sources.sha256") == rows, "Verification manifest mismatch")
        print("Verified Lean and support file fingerprints.")
    elif not args:
        build(graph, rows)


if __name__ == "__main__":
    main()
