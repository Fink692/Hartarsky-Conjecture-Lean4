"""Fresh build and kernel replay for Hartarsky's Conjecture 14. Standard library only."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SINGLE = "standalone/Hartarsky14.lean"
GOAL = "Hartarsky.Audit"
REPLAY = "scripts.Replay"
NEEDED = {
    "Hartarsky.conjecture14",
    "HartarskyAudit.target",
    "Hartarsky.Paper.via_flips",
    "Hartarsky.Paper.greatest_iff",
    "Hartarsky.long_snake",
    "Hartarsky.slow_process",
    "Hartarsky.lower",
    "ActivationTimes.exact_signature",
    "ActivationTimes.unique_maximum",
    "Consumer.two_rounds",
    "Cue.lift_schedule",
    "Hartarsky.upper",
    "Hartarsky.common_neighbours_bound",
    "Hartarsky.Arrival.trace",
    "Hartarsky.Arrival.trace_count",
    "Hartarsky.upper_trace",
    "Hartarsky.upper_asymptotic",
}
# This is an additional source check. The kernel and dependency audits are decisive.
BAD = re.compile(
    r"\b(sorry|admit|sorryAx|native_decide|axiom|opaque|unsafe|partial|extern|implemented_by"
    r"|run_elab|run_tac|initialize|macro|elab|skipKernelTC|ofReduceBool|ofReduceNat)\b"
)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def revision(package: Path, item: dict):
    dep = package / ".lake/packages" / item["name"]
    actual = subprocess.check_output(
        ["git", "-C", dep, "rev-parse", "HEAD"], text=True
    ).strip()
    require(actual == item["rev"], f"Wrong revision for {item['name']}")
    dirty = subprocess.check_output(
        ["git", "-C", dep, "status", "--porcelain", "--untracked-files=no"]
    )
    require(not dirty, f"Tracked changes to {item['name']}")
    return actual


def local_imports(body: str):
    deps = re.findall(r"^import\s+(\S+)", body, re.MULTILINE)
    return sorted(d for d in deps if not d.startswith(("Lean.", "Mathlib.")))


def single_file(src, graph):
    """Concatenate the proof bodies in import order with fresh section scopes."""
    external, sections = set(), []
    for mod in TopologicalSorter(graph).static_order():
        if mod == REPLAY:
            continue
        rel = mod.replace(".", "/") + ".lean"
        body = (src / rel).read_text(encoding="utf8")
        for dep in re.findall(r"^import (\S+)", body, re.MULTILINE):
            if dep.startswith("Mathlib."):
                external.add(dep)
            else:
                require(dep in graph[mod], f"Unexpected import in {mod}")
        body = re.sub(r"^import \S+\s*$", "", body, flags=re.MULTILINE).strip()
        sections.append(f"-- Source: {rel}\nsection\n{body}\nend\n")
    imports = "\n".join(f"import {name}" for name in sorted(external))
    return (
        imports
        + "\n\n/- Hartarsky, Conjecture 14. Lean and Mathlib 4.19.0. -/\n\n"
        + "\n".join(sections)
    )


def snapshot(src: Path):
    files = sorted(ROOT.glob("*.lean")) + sorted((ROOT / "Hartarsky").rglob("*.lean"))
    files.append(ROOT / "scripts/Replay.lean")
    hashes, graph = {}, {}
    for path in [
        ROOT / "lean-toolchain",
        ROOT / "lake-manifest.json",
        ROOT / "lakefile.toml",
        *files,
    ]:
        rel = path.relative_to(ROOT)
        data = path.read_bytes()
        hashes[rel.as_posix()] = hashlib.sha256(data).hexdigest()
        (src / rel).parent.mkdir(exist_ok=True, parents=True)
        (src / rel).write_bytes(data)
        if path.suffix != ".lean":
            continue
        mod = ".".join(rel.with_suffix("").parts)
        body = data.decode("utf8")
        # Only the checker itself inspects compiler-generated constants.
        if mod != REPLAY:
            require(not BAD.search(body), f"Review proof source {mod}")
        if mod == "Hartarsky":
            require(
                body.splitlines()
                == [
                    "import Hartarsky.Main",
                    "import Hartarsky.SnakeMetric",
                    "import Hartarsky.Semantics",
                ],
                "Unexpected library entry point",
            )
        graph[mod] = local_imports(body)
    require(REPLAY in graph and not graph[REPLAY], "Replay must stand alone")
    seen = set()
    todo = [GOAL]
    while todo:
        node = todo.pop()
        require(node in graph, f"Missing local source {node}")
        if node not in seen:
            seen.add(node)
            todo.extend(graph[node])
    require("Cue" in seen and "Hartarsky.Main" in seen, "Incomplete audit imports")
    require(seen == set(graph) - {REPLAY}, f"Check omitted files {set(graph) - seen}")
    single = ROOT / SINGLE
    data = single.read_bytes()
    require(
        data.decode("utf8") == single_file(src, graph), "Standalone source out of date"
    )
    (src / "standalone").mkdir()
    (src / SINGLE).write_bytes(data)
    hashes[SINGLE] = hashlib.sha256(data).hexdigest()
    return hashes, graph


def check_reports(body: str, report: str):
    names = re.findall(r"^#print axioms (\S+)\s*$", body, re.MULTILINE)
    actual = {}
    for name, axioms in re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        report,
    ):
        deps = {a.strip() for a in axioms.split(",") if a.strip()}
        require(name not in actual and deps <= ALLOWED, f"Check {name} {deps}")
        actual[name] = sorted(deps)
    require(
        NEEDED <= actual.keys() and sorted(actual) == sorted(names),
        "Missing axiom report",
    )
    require("theorem Hartarsky.conjecture14 :" in report, "Missing theorem printout")
    return actual


def run(package: Path, out: Path, jobs: int):
    start = time.monotonic()
    src, lib = out / "src", out / "lib"
    hashes, graph = snapshot(src)
    (lib / "Hartarsky").mkdir(parents=True)
    pins = json.loads((ROOT / "lake-manifest.json").read_bytes())
    versions = {p["name"]: revision(package, p) for p in pins["packages"]}
    given = json.loads((package / "lake-manifest.json").read_bytes())
    require(pins["packages"] == given["packages"], "Mismatched dependency manifest")
    require(
        (package / "lean-toolchain").read_text().strip()
        == (src / "lean-toolchain").read_text().strip(),
        "Mismatched toolchain",
    )
    paths = [
        str(package / ".lake/packages" / name / ".lake/build/lib/lean")
        for name in versions
    ]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib), *paths]))
    version = subprocess.check_output(
        ["lean", "--version"], cwd=src, env=env, text=True
    ).strip()
    pin = (src / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {pin}," in version, version)
    print(out, version, "mathlib", versions["mathlib"], sep="\n", flush=True)

    def lean(log, args):
        result = subprocess.run(
            ["lean", "-j2", "-t0", "-DwarningAsError=true", *args],
            check=False,  # Save the transcript before checking the exit status.
            env=env,
            cwd=src,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        (out / log).write_bytes(result.stdout)
        s = result.stdout.decode("utf8")
        require(
            result.returncode == 0
            and not re.search(
                r"PANIC|uncaught exception|warning:|error:|sorry|failed to", s, re.IGNORECASE
            ),
            f"See {log}\n{s[-2000:]}",
        )
        return s

    def build(mod):
        rel = Path(*mod.split("."))
        obj = (lib / rel).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        lean(mod + ".log", ["-o", obj, rel.with_suffix(".lean")])
        require(obj.stat().st_size > 0, f"No olean for {mod}")
        print("Built", mod, flush=True)

    def replay(mod):
        msg = lean("replay." + mod + ".log", ["--run", "scripts/Replay.lean", mod])
        match = re.fullmatch(
            rf"Replayed {re.escape(mod)} declarations=(\d+) codegen=(\d+) axioms=#\[([^\]]*)\]",
            msg.strip(),
        )
        require(match is not None, f"Unexpected replay of {mod}")
        print(msg.strip(), flush=True)
        deps = sorted(a.strip() for a in match[3].split(",") if a.strip())
        require(set(deps) <= ALLOWED, f"Unexpected dependency in {mod}")
        return {"declarations": int(match[1]), "codegen": int(match[2]), "axioms": deps}

    order = TopologicalSorter(graph)
    order.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            group = order.get_ready()
            list(pool.map(build, group))
            order.done(*group)
        axioms = check_reports(
            (src / "Hartarsky/Audit.lean").read_text(encoding="utf8"),
            (out / (GOAL + ".log")).read_text(encoding="utf8"),
        )
        standalone = lean("standalone.log", [SINGLE])
        same = check_reports((src / SINGLE).read_text(encoding="utf8"), standalone)
        require(same == axioms, "Standalone dependency reports differ")
        print("Built standalone proof", flush=True)
        mods = sorted(set(graph) - {REPLAY})
        checked = dict(zip(mods, pool.map(replay, mods), strict=True))
    for rel, digest in hashes.items():
        for folder in [ROOT, src]:
            require(
                hashlib.sha256((folder / rel).read_bytes()).hexdigest() == digest,
                f"Changed {rel}",
            )
    summary = {
        "lean": version,
        "packages": versions,
        "sha256": hashes,
        "axioms": axioms,
        "local_imports": {m: sorted(v) for m, v in graph.items()},
        "replay": checked,
        "seconds": round(time.monotonic() - start, 2),
    }
    (out / "summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf8"
    )
    print(
        f"Passed {len(mods)} proof modules, {len(axioms)} axiom reports,"
        f" {summary['seconds']} seconds."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--package",
        type=Path,
        default=ROOT,
        help="pinned Lake package with built dependencies",
    )
    parser.add_argument(
        "--output", type=Path, help="new directory, defaults to a fresh temp folder"
    )
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument(
        "--write-standalone",
        action="store_true",
        help="regenerate the flattened source before checking it",
    )
    args = parser.parse_args()
    if args.write_standalone:
        graph = {}
        for path in [
            *sorted(ROOT.glob("*.lean")),
            *sorted((ROOT / "Hartarsky").rglob("*.lean")),
        ]:
            mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            graph[mod] = local_imports(path.read_text(encoding="utf8"))
        (ROOT / SINGLE).parent.mkdir(exist_ok=True)
        (ROOT / SINGLE).write_text(
            single_file(ROOT, graph), encoding="utf8", newline="\n"
        )
    if args.output:
        require(
            not args.output.resolve().is_relative_to(ROOT / "Hartarsky"),
            "Build outside the proof directory",
        )
        args.output.mkdir(parents=True, exist_ok=False)
        folder = args.output.resolve()
    else:
        folder = Path(tempfile.mkdtemp(prefix="hartarsky-")).resolve()
    run(args.package.resolve(), folder, args.jobs)
