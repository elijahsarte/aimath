"""Full project gate. Use pinned existing dependencies and compile only the local proof modules."""

import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

from verify_python import HERE, REPO, SOURCES, verify_all


MODULES = ("Pebbling", "Clique", "Reduction", "Lifting", "Dense", "Minimal", "Support", "Potential", "Dyadic",
           "NearClique", "PacketRouting", "CoreFeeding", "OriginalLemke", "PathWeights", "PathTransfers",
           "RelayDiscount", "LargeSupportRouting", "MovePlans", "LemkeReplay", "PlanRequirements",
           "ApexPackets", "LinearDemands", "PacketCovers", "CoreWeights", "ManyPacketDiscounts",
           "PartitionScores", "ShallowRelays", "IntegerFlowCuts", "LemkeFiberConnectivity", "SplitExitRouting",
           "ForestStocks", "LemkeRootedBounds", "Assembly", "ColumnHeights", "ColumnWitness", "TreeOffers")
THEOREMS = (
    "Assembly.sound", "Assembly.substitute", "assembly_iff_solvable",
    "column_product", "sufficient_height_cost", "partner_height_cost", "sharp_active_bound",
    "no_gap_of_sharp_cuts", "parity_of_sharp_cuts", "partner_parity", "column_witness",
    "tree_offer_sound", "tree_offer_solves",
    "dyadic_le_iff", "dyadic_lip", "dyadic_sum", "dyadic_gap",
    "dyadic_mono", "dyadic_active_bound", "no_gap_of_height_cuts", "parity_of_height_cuts",
    "occupied_path", "full_layer_solves", "compress_legal", "clique_obstruction",
    "clique_root_bound", "order_le_sufficient", "order_le_rooted_sufficient", "clique_sufficient",
    "large_clique_exact", "graham_clique_of_excess", "retained_mass", "retain_bound",
    "Produces.map_allowing_collapse", "sufficient_of_weak_retraction",
    "sendLayerPairs_produces", "inward_layer_route_produces", "inward_layer_retained_cap",
    "small_counterexample", "full_layer_route", "gather_legal", "dense_root_sufficient",
    "subconfig_of_size", "two_from_double", "dense_product_exact", "bounded_complement_exact",
    "matching_deleted_clique_exact", "exact_donor_bound", "minimal_clique_counterexample",
    "clique_from_two_layers", "walk_to_empty", "occupied_walk_solves", "two_paths_produce_pair",
    "two_paths_cross_hole", "stack_crosses_hole", "edge_collects_four",
    "relay_crosses_occupied_edge", "parityPotential_step", "parityPotential_solvable",
    "roundedPotential_solvable", "split_outer_obstruction", "proper_retraction_breaks_bound",
    "terminal_piles_lower_bound", "six_cycle_proper_retraction", "retain_bound_on",
    "donor_two_on", "BoundedMissing.induce", "bounded_missing_from_base_order", "relay_to_walk",
    "packets_along_walk", "feed_three_across_edge", "meeting_walks_solve", "excess_supplies_pairs",
    "eight_pebbles_split", "feed_core_excess", "feed_core_excess_at_least",
    "original_square_order_lower", "original_square_target",
    "walk_weight_delivers", "path_weight_solves", "path_transfers_solve", "relay_discount_packets",
    "small_fringe_solves_core", "weighted_pebble_balance", "legal_batch_produces", "replay_batches_produces",
    "replay_batches_solves", "lemke_encoded_plan_solves", "plan_requirements_solve",
    "purchase_configuration", "paid_plan_solves",
    "discounted_walk_packet", "apex_intermediate_solves", "linear_demands_from_bounded", "linear_root_credit",
    "independent_fiber_delivery", "independent_fiber_packet_delivery", "fiber_projection_walk_solves",
    "centered_product_sufficient", "independent_walks_produce", "sufficient_core_packets",
    "lift_weight_bound_through_packets", "core_weight_necessary",
    "pooled_discounted_packets", "discounted_meeting_solves", "combine_priced_offers",
    "combine_three_source_deliveries",
    "collect_from_disjoint_branches", "sum_discounts_by_level", "count_largest_discounts",
    "retained_through_mass", "omitted_layer_cost_of_unsolved", "retained_rooted_sufficient",
    "layer_ceiling_budget", "transpose_retained_unsolved", "two_axis_omitted_cost_of_unsolved",
    "send_budgeted_pairs", "split_capped_pairs", "paid_branches_produce",
    "gather_with_stock_legal", "gathered_target_mass_of_unsolved", "gathered_donor_unsolved",
    "gathered_donor_cost_of_unsolved", "gathered_ceiling_lower",
    "original_root_5_7_walk_length", "original_root_5_7_stack_price",
    "original_root_5_7_sufficient_of_ranges", "original_square_rooted_order_lower",
    "original_root_2_7_cycle_omission_costs", "original_product_sufficient_of_twin",
    "original_retained_cycle_sufficient", "original_root_2_7_twin_cycle_costs",
    "original_root_2_7_stack_price", "original_root_2_7_sufficient_of_ranges",
    "partition_score_necessary", "combine_partition_scores", "shallow_relay_budget",
    "capacity_pays_for_occupied_routes", "occupied_routes_deliver_four", "four_packets_cross_two_relays",
    "flow_cut_identity", "residual_cut_certificate", "residual_cut_saturation",
    "fiberReached_walk", "original_fiber_cut_census", "original_fiber_lobe_isolated",
    "original_fiber_star_anchor", "original_fiber_star_connected",
    "surviving_high_coordinate_in_main_fiber", "original_main_fiber_has_four",
    "original_main_fiber_has_five", "original_fiber_lobe_zero_requires_six",
    "original_fiber_lobe_one_requires_two", "common_surviving_column",
    "closed_cut_contains_walk", "original_high_pairs_have_cross_edge",
    "split_exit_core_demand", "split_exit_routes_four",
    "unsolved_stock_below_walk_price", "sweep_send_at_most_excess", "sweep_stock_cap",
    "packets_with_receiver_reserve", "transfer_preserves_occupied",
    "shared_stock_paths_cross_hole", "support44_forest_route",
    "layered_arrival_step", "support13_antipodal_route", "support13_midpoint_tree_route",
    "adjacent_stock_one_exit",
    "outsideStock_add_pile", "moves_restrict_until_entry", "first_entry_from_outside",
    "outside_entry_crosses_occupied_path", "solves_iff_first_entry",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd, env=None, strict=False):
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if proc.returncode or (strict and re.search(r"\b(?:warning|error):", proc.stdout)):
        raise RuntimeError(f"Command failed: {args}\n{proc.stdout}")
    return proc.stdout.strip()


def snapshot():
    sources = set(SOURCES.glob("*.lean"))
    if sources != {SOURCES / (name + ".lean") for name in MODULES}:
        raise ValueError("Project module inventory differs from the audited list")
    for path in sources:
        if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|^\s*#?exit\b",
                     path.read_text(encoding="utf-8"), flags=re.MULTILINE):
            raise ValueError(f"Unapproved declaration or proof escape in {path.name}")
    support = {"column_heights.py", "column_witness.py", "antipode_trees.cpp", "antipode_trees.py",
               "antipode_plans.json", "finite_checks.py", "eight_checks.py", "nine_checks.py", "lemke9.txt",
               "support_checks.py", "six_cut_checks.py", "seven_cut_checks.py", "square_cut_search.py",
               "nine_cut_checks.py", "square_paths.py", "potential_checks.py",
               "ten_cut_checks.py", "ten_cut_accelerated.py", "ten_cut_acceleration.c", "wide_cut_frontier.py",
               "eleven_cut_targets.py", "wide_cut_acceleration.c", "factor_transfer_checks.py",
               "apex_packets.py", "plan_requirements.py",
               "floor_covers.py", "floor_covers.json", "rooted_capped_covers.py",
               "root3_capped_covers.json", "root3_pair_covers.json", "root3_square_covers.json",
               "root38_capped_covers.json",
               "midpoint_search.py", "midpoint_search.c",
               "paired_covers.py", "paired_covers.json", "twelve_cut_targets.py", "twelve_cut_acceleration.c",
               "heavy_box_frontier.py", "fifteen_cut_exceptions.py", "forest_stock.py", "detached_shapes.py",
               "reserve_prices.py", "reserved_cuts.py", "reserved_templates.py", "sixteen_detached.py", "wider_cut_targets.py",
               "double_relays.py",
               "near_balanced_checks.py", "near_balanced_acceleration.c", "balanced_core_cnf.py",
               "balanced_large_targets.py", "fiber_projection_cnf.py", "fiber_requirements.py",
               "core_deletion_cnf.py", "fixed_cut_cnf.py", "occupied_upgrade_cnf.py", "twin_enlargement_checks.py",
               "path_constraints.py", "relay_capacity_cnf.py", "occupied_upgrade_cnf.py", "priced_trees.py",
               "CheckPebblingLRAT.lean",
               "heavy_frontier_acceleration.c", "seventeen_large_targets.py",
               "sole_detached_target.py", "coupled_midpoint.c", "coupled_midpoint.py",
               "path_spectrum.py", "geodesic_demands.py", "support6_moves.json",
               "height_cuts.py", "dyadic_checks.py", "verify_python.py", "verify_build.py", "lake-manifest.json", "lakefile.toml", "lean-toolchain"}
    files = sources | {HERE / name for name in support} | {REPO / ".build" / "aimath_verification.py"}
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)}


def witness_declarations():
    def lean_list(rows):
        return "[" + ", ".join("(" + ", ".join(map(str, row)) + ")" for row in rows) + "]"

    witnesses = json.loads((HERE / "support6_moves.json").read_text(encoding="utf-8"))
    checks = [f"example : Pebbling.lemkePlanAccepts {root} {lean_list(stock)} {lean_list(moves)} = true := by decide"
              for root, stock, moves in witnesses]
    return "\n".join(checks) + "\n", len(checks)


def main():
    from finite_checks import LEMKE
    from reserved_templates import verify_reserved_templates
    from sixteen_detached import verify_sixteen_detached
    from twin_enlargement_checks import verify_twin_enlargement

    start = time.monotonic()
    before = snapshot()
    definition = (SOURCES / "OriginalLemke.lean").read_text(encoding="utf-8")
    edges = re.search(r"def originalLemkeEdges[^\n]*\n\s*\[([^\]]+)\]", definition)
    entries = tuple((int(u) + 1, int(v) + 1)
                    for u, v in re.findall(r"\((\d+), (\d+)\)", edges[1])) if edges else ()
    if entries != LEMKE[0]:
        raise ValueError("Lean and Python original Lemke edge lists differ")
    verify_all(accelerate_cuts=True)
    verify_reserved_templates(14, (0x8, 0x800))
    verify_sixteen_detached()
    verify_twin_enlargement()
    pin = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = json.loads((HERE / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = HERE / manifest["packagesDir"]
    if not packages.is_dir():
        from sys import path
        path.insert(0, str(REPO))
        from build_research import shared_packages
        packages = shared_packages(HERE)
    dependencies = []
    for entry in manifest["packages"]:
        directory = packages / entry["name"]
        if run(["git", "rev-parse", "HEAD"], directory) != entry["rev"]:
            raise ValueError(f"Dependency revision differs from pin: {entry['name']}")
        dependencies.append(directory / ".lake" / "build" / "lib" / "lean")
    lean = ["elan", "run", pin, "lean"]
    version = run(lean + ["--version"], HERE)
    if pin.rsplit(":v", 1)[-1] not in version:
        raise ValueError("Unexpected Lean toolchain")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="aimath-pebbling-gate-") as temp:
        output = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [output, *dependencies])),
                   LEAN_NUM_THREADS="2")
        for module in MODULES:
            src = SOURCES / (module + ".lean")
            run(lean + ["-j", "2", "-DwarningAsError=true", "-R", str(SOURCES), "-o",
                        str(output / (module + ".olean")), str(src)], SOURCES, env, strict=True)
            print(f"Kernel checked {module} without warnings", flush=True)
        audit = output / "Audit.lean"
        checks, count = witness_declarations()
        from antipode_trees import antipode_declarations
        routes, route_count = antipode_declarations()
        audit.write_text("import Assembly\nimport ColumnWitness\nimport TreeOffers\n"
                         "import NearClique\nimport PathTransfers\nimport LemkeReplay\nimport RelayDiscount\n"
                         "import CoreFeeding\nimport Dyadic\nimport Potential\nimport LargeSupportRouting\nimport PlanRequirements\n"
                         "import ApexPackets\nimport LinearDemands\nimport PacketCovers\nimport CoreWeights\n"
                         "import ManyPacketDiscounts\n"
                         "import PartitionScores\nimport ShallowRelays\nimport IntegerFlowCuts\n"
                         "import LemkeFiberConnectivity\nimport SplitExitRouting\nimport ForestStocks\n"
                         "import LemkeRootedBounds\n"
                         + "".join(f"#print axioms Pebbling.{name}\n"
                         for name in THEOREMS) + checks + routes, encoding="utf-8")
        report = run(lean + ["-j", "2", "-DwarningAsError=true", str(audit)], output, env, strict=True)
        for name in THEOREMS:
            match = re.search(rf"'Pebbling\.{name}' (?:depends on axioms:\s*\[([^]]*)\]|"
                              rf"does not depend on any axioms)", report)
            if not match:
                raise ValueError(f"Missing axiom report for {name}: {report}")
            axioms = {a.strip() for a in (match.group(1) or "").split(",") if a.strip()}
            if not axioms <= STANDARD_AXIOMS:
                raise ValueError(f"Unexpected axioms for {name}: {axioms}")
        print(report)
        print(f"Kernel replayed {count} concrete support-six move plans and {route_count} antipodal plans without warnings", flush=True)
    if before != snapshot():
        raise RuntimeError("Research inputs changed during verification")
    print(f"Verified {len(MODULES)} modules, {len(THEOREMS)} named results, and source integrity "
          f"in {time.monotonic() - start:.2f}s.")


if __name__ == "__main__":
    main()
