"""OpenAI Codex. Supplemental Cross audit using existing .proof prerequisites."""
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
from graphlib import TopologicalSorter

from verify_build import HERE, STANDARD_AXIOMS, run


def inputs():
    files = [*HERE.glob("Cross*.lean"), HERE/"lean-toolchain", HERE/"lake-manifest.json",
             *list((HERE/".proof").glob("*.olean"))]
    return {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}


def verify():
    before = inputs()
    modules = {p.stem: p.read_text(encoding="utf-8") for p in HERE.glob("Cross*.lean")}
    names = []
    graph = TopologicalSorter()
    for key, src in modules.items():
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|^\s*#?exit\b",
                     src, re.M):
            raise ValueError(key)
        names.extend(re.findall(r"^theorem\s+(\S+)", src, re.M))
        graph.add(key, *re.findall(r"^import (Cross\w+)", src, re.M))
    if len(modules) < 73 or len(set(names)) < 143 or not {
        "stock_prepend", "six_edge_middle_stock", "six_edge_middle_empty",
        "corner_four_stock", "corner_square_stock",
        "corner_triplet_credit", "corner_two_triplets", "matched_square_ceiling",
        "matched_square_saving_one_full", "cycle_eighteen_corner_budget",
        "corner_odd_fiber_budget",
        "cycle_spread_weighted", "cycle_rotated_budget",
        "CrossFamily.exact_codegree", "CrossFamily.odd_two", "CrossFamily.dense",
        "CrossFamily.exact_pair_corner_cycle", "CrossFamily.exact_corner_cycle",
        "CrossLayers.centered", "CrossFamily.exact_sharper_cycle", "CrossFamily.spaced", "CrossFamily.long", "CycleMatch.short",
        "CrossFamily.exact_cube", "CrossFamily.oddEight", "CrossFamily.exact_codegree_eight",
        "CrossFamily.exact_partner_eight", "CrossFamily.exact_partner", "CrossFamily.unit"}.issubset(names):
        raise ValueError("Cross coverage")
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
    lean.extend(["-j", "1", "-DwarningAsError=true"])
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        out = Path(folder)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, HERE/".proof", *deps])),
                   LEAN_NUM_THREADS="1")
        for name in graph.static_order():
            run(lean + ["-o", str(out/(name+".olean")), name+".lean"], HERE, env, strict=True)
            print("Checked", name, flush=True)
        audit = out/"AuditCross.lean"
        audit.write_text("".join(f"import {m}\n" for m in modules)
                         + "".join(f"#print axioms Pebbling.{n}\n" for n in names),
                         encoding="utf-8")
        report = run(lean + [str(audit)], out, env, strict=True)
        for name in names:
            match = re.search(rf"'Pebbling\.{re.escape(name)}' (?:depends on axioms:\s*\[([^]]*)\]|"
                              r"does not depend on any axioms)", report)
            if not match or not {x.strip() for x in (match[1] or "").split(",")
                                 if x.strip()} <= STANDARD_AXIOMS:
                raise ValueError((name, report))
    if before != inputs():
        raise ValueError("Inputs changed during replay")
    print("Checked", len(modules), "Cross modules and", len(names), "theorems")


if __name__ == "__main__":
    verify()
