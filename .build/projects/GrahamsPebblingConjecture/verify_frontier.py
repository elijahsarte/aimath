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
OriginalLemke MovePlans LemkeReplay Assembly Dense""".split()
STAGED = """ReservePrice GreedyGap ConnectedClique DenseFan CodegreeClique
CheapClique CheapPartner DonorCompression FinalNeighbor DonorBonus QuadraticClique
PrismSeed PrismMass PrismCenter BoxCover BoxRoutes BoxProduct""".split()
RESULTS = """reserve_price_lower solvable_iff_reserve_prices descending_obstruction
dense_clique_bound graham_dense_clique DenseFan.double RootCodegree.fan
RootCodegree.cheap RootCodegree.base codegree_clique_exact cheap_dense_double
cheap_dense_clique common_two_all_cliques cheap_extract cheap_partner codegree_partner
donor_compression_limit clique_small_of_double DenseDouble.critical dense_clique_reduction
unit_pair Assembly.used_pair final_neighbor occupied_final_neighbor final_send distinct_supply
final_unique final_hole expensive_solves expensive_finals donor_bonus quadratic_donor_pairs
expensive_empty universal_donor_pairs donor_mass_bound quadratic_clique_reduction
prism_lift shift_other_pairs prism_seed_clique odd_core_seed_clique donor_mass_deficit
prism_mass quarter_prism_clique
edge_prism_lift shift_to_center prism_seed_center odd_core_seed_center Box.read_sum Box.need Box.prune Box.cut Box.finish
Box.route Box.same_mass Box.universal_root""".split()
GRAPHS = [f"Box.Graph{i}.{name}" for i in range(3) for name in
          ("all_universal_targets", "original_all_cliques")]


def inputs():
    files = [HERE / (name + ".lean") for name in STAGED]
    names = []
    for path in files:
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|^\s*#?exit\b",
                     source, re.MULTILINE):
            raise ValueError(path)
        prefix = "Box." if path.stem in ("BoxCover", "BoxRoutes", "BoxProduct") else ""
        names.extend(prefix + name for name in re.findall(r"^theorem\s+(\S+)", source, re.MULTILINE))
    if names != RESULTS:
        raise ValueError(names)
    files.extend(HERE / name for name in ("verify_frontier.py", "dense_fan.py", "reserve_price.py",
                 "reserve_price.cpp", "reserve_census.py", "greedy_gap.py", "prism_seed.py",
                 "box_generate.py", "mixed_reserve.py", "mixed_plans.json"))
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
        from box_generate import module
        for i in range(3):
            generated = module(i)
            if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|^\s*#?exit\b",
                         generated, re.MULTILINE):
                raise ValueError(f"Unapproved declaration in graph {i}")
            src = out / f"Graph{i}.lean"
            src.write_text(generated, encoding="utf-8")
            run(lean + ["-o", str(src.with_suffix(".olean")), str(src)], out, env, strict=True)
            print("Checked graph", i, flush=True)
        audit = out / "Frontier.lean"
        checks = detour_declarations()
        if checks.count("example :") != 64:
            raise ValueError("Replay coverage")
        audit.write_text("".join(f"import {m}\n" for m in ["LemkeReplay", *STAGED, "Graph0", "Graph1", "Graph2"])
                         + "".join(f"#print axioms Pebbling.{n}\n" for n in RESULTS + GRAPHS)
                         + checks, encoding="utf-8")
        report = run(lean + [str(audit)], out, env, strict=True)
        for name in RESULTS + GRAPHS:
            match = re.search(rf"'Pebbling\.{re.escape(name)}' (?:depends on axioms:\s*\[([^]]*)\]|"
                              r"does not depend on any axioms)", report)
            if not match or not {x.strip() for x in (match[1] or "").split(",")
                                 if x.strip()} <= STANDARD_AXIOMS:
                raise ValueError((name, report))
        print(report)
    if inputs() != before:
        raise ValueError("Research inputs changed")
    print("Verified", len(STAGED), "staged modules,", len(RESULTS + GRAPHS), "results, 64 detours and integrity")


if __name__ == "__main__":
    verify()
