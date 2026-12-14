"""Supplement the ongoing project gate with a clean audit of staged Graham proofs."""
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

from verify_build import HERE, SOURCES, STANDARD_AXIOMS, run, snapshot
from greedy_gap import detour_declarations

BASE = """Pebbling Clique Reduction Lifting Support PacketRouting LinearDemands
OriginalLemke MovePlans LemkeReplay Assembly""".split()
STAGED = """ReservePrice GreedyGap ConnectedClique DenseFan CodegreeClique
CheapClique CheapPartner DonorCompression""".split()
RESULTS = """reserve_price_lower solvable_iff_reserve_prices descending_obstruction
dense_clique_bound graham_dense_clique DenseFan.double RootCodegree.fan
RootCodegree.cheap RootCodegree.base codegree_clique_exact cheap_dense_double
cheap_dense_clique common_two_all_cliques cheap_extract cheap_partner codegree_partner
donor_compression_limit clique_small_of_double DenseDouble.critical dense_clique_reduction""".split()


def inputs():
    files = [HERE / (name + ".lean") for name in STAGED]
    names = []
    for path in files:
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|^\s*#?exit\b",
                     source, re.MULTILINE):
            raise ValueError(path)
        names.extend(re.findall(r"^theorem\s+(\S+)", source, re.MULTILINE))
    if names != RESULTS:
        raise ValueError(names)
    files.extend(HERE / name for name in ("verify_frontier.py", "dense_fan.py", "reserve_price.py",
                 "reserve_price.cpp", "reserve_census.py", "greedy_gap.py"))
    return snapshot(), {p: hashlib.sha256(p.read_bytes()).digest() for p in files}


def verify():
    before = inputs()
    pin = (HERE / "lean-toolchain").read_text().strip()
    manifest = json.loads((HERE / "lake-manifest.json").read_text())
    packages = HERE / manifest["packagesDir"]
    version = pin.split(":")[-1]
    if not packages.is_dir():
        packages = Path(os.environ.get("GRAHAM_PACKAGES",
            f"/workspaces/.lean-dashboard/aimath-shared/MathGPT/Lean/{version}/packages"))
    deps = []
    for entry in manifest["packages"]:
        directory = packages / entry["name"]
        if run(["git", "rev-parse", "HEAD"], directory) != entry["rev"]:
            raise ValueError(entry["name"])
        deps.append(directory / ".lake/build/lib/lean")
    lean = ["elan", "run", pin, "lean"]
    if version.removeprefix("v") not in run(lean + ["--version"], HERE):
        raise ValueError(pin)
    lean.extend(["-j", "2", "-DwarningAsError=true"])
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        out = Path(folder)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *deps])),
                   LEAN_NUM_THREADS="2")
        for name in BASE + STAGED:
            src = SOURCES if name in BASE else HERE
            run(lean + ["-R", str(src), "-o", str(out / (name + ".olean")),
                        str(src / (name + ".lean"))], src, env, strict=True)
            print("Checked", name, flush=True)
        audit = out / "Frontier.lean"
        checks = detour_declarations()
        if checks.count("example :") != 64:
            raise ValueError("Replay coverage")
        audit.write_text("".join(f"import {m}\n" for m in ["LemkeReplay", *STAGED])
                         + "".join(f"#print axioms Pebbling.{n}\n" for n in RESULTS)
                         + checks, encoding="utf-8")
        report = run(lean + [str(audit)], out, env, strict=True)
        for name in RESULTS:
            match = re.search(rf"'Pebbling\.{re.escape(name)}' (?:depends on axioms:\s*\[([^]]*)\]|"
                              r"does not depend on any axioms)", report)
            if not match or not {x.strip() for x in (match[1] or "").split(",")
                                 if x.strip()} <= STANDARD_AXIOMS:
                raise ValueError((name, report))
        print(report)
    if inputs() != before:
        raise ValueError("Research inputs changed")
    print("Verified", len(STAGED), "staged modules,", len(RESULTS), "results, 64 detours and integrity")


if __name__ == "__main__":
    verify()
