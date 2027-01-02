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
OriginalLemke MovePlans LemkeReplay Assembly Dense Potential IntegerFlowCuts""".split()
STAGED = """ReservePrice GreedyGap ConnectedClique DenseFan CodegreeClique
CheapClique CheapPartner DonorCompression FinalNeighbor DonorBonus QuadraticClique
PrismSeed PrismMass PrismCenter BoxCover BoxRoutes BoxProduct
IntervalSavings PrismDemand SpiderReserve SpiderBudget SpiderLeaf SiblingReserve
TreeQuota TreeCombine TreeScalar TreePrune TreeSaturation TreeMoves
TreeExtract TreePull TreeOddScalar TreeLayout TreeProductOdd
TreeYield TreeOrdinary
TreeDemand TreeRead TreeTransfer OddClique TreeProfile PrismResidual
CommonGateway FourCycle GatewayProduct GatewayOdd GatewayBudget GatewayPatterns
GatewayCharge CodegreePartner CodegreeExact GatewayCover LeafReserve ExitReserve EarTransfer
LateralReserve PentagonCost PentagonReserve PairTopUp PentagonBarrier
RelayBarrier PentagonRelay LayerValue LateralSingle PentagonMass
PentagonCombined PentagonFeed PentagonSeven LateralSpare PentagonThirds
RowPentagon RowStock RowAsymmetric QuadTransfer PentagonEighths
PentagonArithmetic SoloArm QuadOrder FlatBridge RowOptimum RowBalance RowExact
PentagonFifths RowOdd PentagonDemand PentagonSharp RowFrame RowBridge RowMatching
MatchedPentagon LinearPartner CeilingPartner RowUpgrade PentagonBoundary OddBoundary
PentagonNeighbor PentagonImprove PentagonDegree OddStock OddImprove OddDegree
BlockedRows BlockedPentagon BlockedOdd DegreeBudget SparseDegrees ParityTransfer
ParityBudget ParityMatching RowCascade GainTransfer CascadeMatching PartialStock
PartialMatching CascadeDelete CascadeRows SupportedStock PentagonFifteenths
JointPair JointSweep JointStock
ParityCharge GainCeiling OverlapBudget OverlapArm PentagonSeventeenths
BilateralBudget BilateralCharge BilateralArm CombinedBudget CombinedCharge
PentagonCombinedBound PentagonFraction MatchTax TaxStock MatchedCharge MatchedBudget
PentagonMatchedBound ScaledFee EvenDonation ScaledSweep ScaledStock ScaledCharge
ScaledBudget PentagonScaledBound PentagonScaled QuarterFee QuarterCases QuarterRoute
EvenQuarter QuarterSweep QuarterStock QuarterCharge QuarterBudget
PentagonQuarterBound PentagonQuarter GatewayProfit ProfitStock PentagonProfit
OddArm OddFork OddAssist OddBalance OddBridge PentagonOddFork PentagonClosed PentagonIterate
PentagonAffine PentagonLinear PentagonTower PentagonGrowth PentagonSlope PentagonSaving
VirtualMove VirtualStock VirtualDegree VirtualGraham OddFour SupportCredit
VirtualThird ThirdDegree ThirdGraham ThirdTower ThirdClosed ThirdProduct
LocalFill LocalDegree LocalGraham SparseFill SparseDegree SparsePairs SparseCover SparseGraham
ExteriorCost ExteriorTransfer ExteriorCore ForcedExterior ExteriorNecessary
RadiusBudget RadiusSmall RadiusFour RadiusOdd ExteriorBase ExteriorExact ExteriorSeven ExteriorChain ChainExact
ExteriorRank ExteriorHeight ExteriorEight LadderGraph LadderStep LadderExact
OddMinimal DeepRoutes DeepDouble DeepStock DeepSize DeepEmpty ForkedOdd DeepTriple
LongCap LongCount LongSlack LongSpread LongGraham LongProfile FivePairs
WaveEdge WaveCut WaveLimit WaveSend WaveForce WaveProfile WaveOdd
BalanceExact ResidualReach IntegralTransport RelayNetwork RelayTally RelayCut
WaveBarrier BypassCut BypassPay TwoLongOne
CliqueDefect CliqueSlack HeavyTriangle IndependentCenter ReachableDonor FinalCap
TwoFinals FinalPacking StarReduction StarBound RootCut FullRelay RelayBoundary
DeepBoundary FourGather FourConnected
GatePrune ThreeGates OrderWave OrderBypass OrderPay OrderFork SharedEnds ThreeLong""".split()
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
Box.route Box.same_mass Box.universal_root
marked_walk_saving four_short_mark withdraw_pairs expensive_pair_mass across_exception
across_large column_rounding spider_reserve Spider.two_tips Spider.interior
Spider.short_leaf Spider.column_step Spider.compression Spider.credit Spider.joint
sibling_allocation sibling_spare TreeQuota.many TreeQuota.unique TreeQuota.spare
TreeQuota.combine RootTree.mass_bound RootTree.attain RootTree.columns
RootTree.threshold RootTree.level_height RootTree.level_cut RootTree.pruning_balance
RootTree.drop_identity RootTree.saturated_stock RootTree.saturated_pairs
RootTree.greedy_add RootTree.load_profile RootTree.realize RootTree.step_bound
RootTree.greedy_lower RootTree.take_pair RootTree.upward_legal RootTree.advance
RootTree.greedy_reachable RootTree.legal_threshold
RootTree.split_units RootTree.extract RootTree.extract_pair
RootTree.pull_pairs RootTree.branch_budget
RootTree.odd_scalar_bound RootTree.scalar_odd
RootTree.column_split RootTree.column_greedy RootTree.pull_legal RootTree.fork_stock
RootTree.layer_double RootTree.pair_join RootTree.branch_choice RootTree.product_odd
RootTree.join_pile RootTree.twice_many RootTree.arrive RootTree.yield_root
RootTree.arrive_children RootTree.initial_children RootTree.sum_credits
RootTree.budget_merge RootTree.mass_decompose RootTree.yield_capacity
RootTree.product_bound
RootTree.split_mass RootTree.extract_mass RootTree.product_demand
RootTree.read_mass RootTree.read_units RootTree.read_column RootTree.read_stock
RootTree.read_initial RootTree.transfer_demand RootTree.transfer_odd
RootTree.weighted_layout odd_clique odd_clique_bound half_reserve half_spare
finite_demand_cutoff interval_blocks even_activation prism_residual
common_gateway unique_expensive_donor square_bound single_far gateway_product
extract_gateway complete_gateway gateway_allocation Gateway.two_private
Gateway.triangle Gateway.shared_pair Gateway.pool Gateway.private_charge
edge_prism_double gateway_charge charged_sum two_ways_product RootCodegree.ways
codegree_product_exact codegree_graham gateway_cover_product leaf_reserve
leaf_cover_graham exit_reserve exit_cover_graham ear_transfer pentagon_bound
lateral_reserve pentagon_ear_cost pentagon_parity pentagon_improved
pentagon_order_bound pair_top_up lateral_top_up Pentagon.exact_barrier
Pentagon.relay_barrier relay_cap pentagon_relay send_layer_value lateral_single
center_budget pentagon_mass relay_alternative pentagon_three_quarters
feed_center feed_alternative pentagon_sevenths lateral_spare spare_alternative
pentagon_thirds pentagon_uniform Row.cross_choice Row.short_send Row.cross_send
Row.yield row_stock Row.asymmetric row_asymmetric quad_transfer strengthened_cap
pentagon_eighths
Pentagon.replenishment_budget solo_arm quad_order_transfer flat_bridge
Row.optimum_symm Row.one_way Row.optimum_attained Row.count_moves Row.flow_bound
Row.exact_deliveries asymmetric_cap pentagon_fifths pentagon_order_fifths
pentagon_three_fifths Row.arm_bound Row.arm_tight Row.odd_budget Row.route_bound
Row.odd_demand Row.ordinary_demand Row.sharp_demand Row.Frame.bounds Row.Frame.route
Row.Frame.regular Row.Frame.add_far Row.Frame.delta Row.Frame.off_add Row.Frame.donor
Row.Frame.boost_full Row.Frame.boost_cases Row.Frame.boost_transfer
Row.Frame.pair_route Row.Frame.match_sum Row.Frame.matched_stock match_arm_cap
pentagon_matching linear_partner_demand linear_partner_graham ceiling_partner_demand
double_at_twice pentagon_large_partner upgrade_row exact_budget frame_pair
active_credit remove_pair_mass pentagon_boundary pentagon_ceiling_boundary
pentagon_partner_step Pentagon.score_bound Pentagon.amount_total Pentagon.send
Pentagon.receivers Pentagon.donor_exists Pentagon.double_upgrade
Pentagon.single_upgrade Pentagon.fill Pentagon.degree_bound Pentagon.degree_graham
OddStock.stock_bound OddStock.bounds OddStock.pay OddStock.send OddStock.receivers
OddStock.donor_exists OddStock.double_upgrade OddStock.single_upgrade OddStock.fill
OddStock.degree_bound OddStock.degree_graham
BlockedRows.saturate BlockedRows.mask_size BlockedRows.upper BlockedRows.certificate
BlockedRows.escape Pentagon.single_cost Pentagon.blocked_bound OddStock.blocked_bound
BlockedRows.blocked_card BlockedRows.budget_le BlockedRows.test
BlockedRows.sparse_degrees parity_transfer Pentagon.parity_budget parity_arm_cap
pentagon_parity_matching Row.cascade row_cascade gain_transfer cascade_arm_cap
pentagon_cascade_matching Row.Frame.partial_sum Row.Frame.partial_stock
pentagon_partial_matching Row.delete_step Row.Frame.donate Row.Frame.weight_add
Row.Frame.near_add Row.Frame.update_sum Row.Frame.pack_add Row.Frame.pack_one
Row.Frame.sweep pile_neighbor rooted_supported Row.Frame.supported_stock
pentagon_eight_fifteenths Row.Frame.gateway_bonus Row.Frame.joint_cases
Row.Frame.joint_route Row.Frame.joint_donate Row.Frame.joint_sweep
Row.Frame.joint_stock
Row.parity_charge row_parity_charge gain_ceiling Pentagon.overlap_budget
overlap_arm_cap pentagon_nine_seventeenths Pentagon.bilateral_budget
Row.bilateral_charge row_bilateral_charge bilateral_arm_cap Pentagon.combined_budget
Row.combined_charge row_combined_charge pentagon_combined_bound
pentagon_order_fraction pentagon_twelve_twenty_thirds Row.Frame.tax_route
Row.Frame.tax_stock Row.fee_bound Row.matched_charge row_matched_charge
Pentagon.matched_budget pentagon_matched_bound Row.scaled_bound Row.scaled_floor
Row.scaled_change Row.scaled_zero Row.Frame.price_le Row.Frame.even_donate
Row.Frame.scaled_donate Row.Frame.scaled_sweep Row.Frame.scaled_stock
Row.scaled_charge row_scaled_charge Pentagon.scaled_budget pentagon_scaled_bound
pentagon_scaled_order pentagon_thirteen_twenty_fifths Row.quarter_bound
Row.quarter_change Row.quarter_step Row.quarter_zero Row.Frame.exceeds
Row.Frame.corner Row.Frame.quarter_cases Row.Frame.quarter_route
Row.Frame.even_quarter Row.Frame.quarter_donate Row.Frame.quarter_sweep
Row.Frame.quarter_stock Row.quarter_charge row_quarter_charge Pentagon.quarter_budget
pentagon_quarter_bound pentagon_quarter_order pentagon_eighteen_thirty_fifths
Row.Frame.withdraw Row.Frame.gateway_pay Row.Frame.short_pay
Row.Frame.prepare Row.Frame.profit_stock pentagon_profit
OddArm.finish OddArm.shift OddArm.feed OddArm.loan OddArm.cross OddArm.token_bound
OddArm.allocation OddArm.cash OddArm.balance OddArm.fork pentagon_odd_fraction
pentagon_closed pentagon_enter PentagonReady.step
pentagon_affine pentagon_linear Row.Frame.order PentagonTower.extend PentagonTower.start
PentagonTower.step Row.Frame.neighbors pentagon_growth PentagonSlope.step slope_closed slope_net
virtual_move Pentagon.redeem Pentagon.simulate Pentagon.virtual_degree Pentagon.virtual_graham
OddStock.stocked_many OddStock.reserve_many OddStock.reserve Row.sharp_four Pentagon.support_credit
Pentagon.simulate_third Pentagon.third_degree Pentagon.third_graham
ThirdTower.step ThirdClosed.start ThirdClosed.step ThirdClosed.product ThirdClosed.uniform
Pentagon.local_fill Pentagon.local_degree Pentagon.local_graham
Pentagon.sparse_fill Pentagon.sparse_degree Pentagon.empty_target Pentagon.no_direct
Pentagon.sparse_pair Pentagon.sparse_cover Pentagon.sparse_graham
exterior_cost exterior_transfer exterior_product exterior_core exterior_test_product
forced_core forced_exterior exterior_necessary exterior_iff
empty_budget short_payment radius_small radius_four radius_odd
radius_exterior exterior_base exterior_exact exterior_product_exact radius_exterior_graham
seven_not_two seven_test seven_exact seven_square
ExteriorChain.one ExteriorChain.product ExteriorChain.radius ExteriorChain.base chain_product_exact chain_graham
ExitRank.chain ExteriorChain.rank chain_iff_rank eight_chain eight_not_one eight_root
Ladder.ranks Ladder.force_step Ladder.depth_bound Ladder.exact_depth Ladder.sufficient
odd_minimal two_supplies relay fork_payment add_spare deep_double pair_units gateway_zero
DeepFailure.order DeepFailure.zero DeepFailure.deep DeepFailure.size DeepFailure.empty
DeepFailure.six DeepFailure.exclusive DeepFailure.impossible forked_odd triple_cap
LongFailure.deep LongFailure.cap LongFailure.vacant LongFailure.short slack_budget
LongFailure.root LongFailure.floor LongFailure.tight two_long_odd LongFailure.split_size
spread_odd Routed.odd routed_chain_graham two_long_product long_profile five_pair_test
wave_edge WaveCut.small WaveCut.edge WaveCut.limit wave_send wave_divide wave_four wave_finish
wave_force LongFailure.shared LongFailure.three_zeros LongFailure.both LongFailure.no_split split_long_odd
balance_realize Transport.delta Transport.extend Transport.augment Transport.integral
Transport.positive Transport.node_sum Transport.tally Transport.thin wave_barrier
Bypass.hold Bypass.paths Transport.Tally.route last_four Bypass.impossible long_plus_one long_slack
clique_minimal clique_defect_one prism_budget long_clique long_chain
pull_failure heavy_triangle independent_center long_center reachable_donor
final_fork_payment final_gateway_zero final_triple_cap final_cap LongFailure.avoid
donor_avoid edge_send final_packing star_reduction degree_center
small_center root_cut full_relay root_flow relay_boundary
deep_boundary five_connected_odd connected_chain LongFailure.common LongFailure.four_gather
LongFailure.five_boundary four_connected_odd four_connected_chain
Assembly.pair_inside Assembly.gate_prune spare_gate three_gates WaveCut.limit_order order_barrier
OrderBypass.hold OrderBypass.paths order_four OrderBypass.impossible order_fork shared_ends
ThreeLong.two ThreeLong.odd three_long_chain""".split()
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
        if path.stem in ("ResidualReach", "IntegralTransport", "RelayNetwork", "RelayTally", "RelayCut"):
            prefix = "Transport."
        if path.stem == "OrderBypass":
            prefix = "OrderBypass."
        if path.stem == "OrderWave":
            names.extend(("WaveCut." if name == "limit_order" else "") + name for name in
                         re.findall(r"^theorem\s+(\S+)", source, re.MULTILINE))
            continue
        if path.stem == "BypassCut":
            prefix = "Bypass."
        if path.stem in ("DeepSize", "DeepEmpty"):
            prefix = "DeepFailure."
        if path.stem == "LongCap":
            prefix = "LongFailure."
        if path.stem in ("WaveCut", "WaveLimit"):
            prefix = "WaveCut."
        if path.stem in ("LadderGraph", "LadderStep", "LadderExact"):
            prefix = "Ladder."
        if path.stem in ("TreeQuota", "TreeCombine"):
            prefix = "TreeQuota."
        if path.stem in ("TreeScalar", "TreePrune", "TreeSaturation", "TreeMoves",
                         "TreeExtract", "TreePull", "TreeOddScalar", "TreeLayout",
                         "TreeProductOdd", "TreeYield", "TreeOrdinary",
                         "TreeDemand", "TreeRead", "TreeTransfer"):
            prefix = "RootTree."
        if path.stem in ("SpiderLeaf", "SpiderBudget"):
            prefix = "Spider."
        if path.stem == "GatewayPatterns":
            prefix = "Gateway."
        if path.stem in ("PentagonBarrier", "RelayBarrier", "PentagonArithmetic",
                         "PentagonNeighbor", "PentagonImprove", "PentagonDegree",
                         "BlockedPentagon", "ParityBudget"):
            prefix = "Pentagon."
        if path.stem in ("RowFrame", "RowBridge", "RowMatching", "PartialStock",
                         "CascadeRows", "JointPair", "JointSweep", "JointStock"):
            prefix = "Row.Frame."
        if path.stem in ("OddFour", "OddStock", "OddImprove", "OddDegree", "BlockedOdd"):
            prefix = "OddStock."
        if path.stem in ("RowPentagon", "RowOptimum", "RowBalance", "RowExact",
                         "RowOdd", "PentagonDemand", "PentagonSharp"):
            prefix = "Row."
        if path.stem in ("BlockedRows", "DegreeBudget", "SparseDegrees"):
            prefix = "BlockedRows."
        if path.stem in ("CascadeDelete", "SupportedStock", "RowCascade"):
            special = {"delete_step": "Row.", "donate": "Row.Frame.",
                       "supported_stock": "Row.Frame.", "cascade": "Row."}
            names.extend(special.get(name, "") + name for name in
                         re.findall(r"^theorem\s+(\S+)", source, re.MULTILINE))
            continue
        if path.stem in ('OddArm', 'OddFork', 'OddAssist', 'OddBalance', 'OddBridge'):
            prefix = "OddArm."
        if path.stem in ('ScaledFee', 'QuarterFee'):
            prefix = "Row."
        if path.stem in ('MatchTax', 'TaxStock', 'EvenDonation', 'ScaledSweep', 'ScaledStock',
                         'QuarterCases', 'QuarterRoute', 'EvenQuarter', 'QuarterSweep',
                         'QuarterStock', 'GatewayProfit', 'ProfitStock'):
            prefix = "Row.Frame."
        if path.stem in ("VirtualThird", "ThirdDegree", "ThirdGraham", "LocalFill", "LocalDegree",
                         "LocalGraham", "SparseFill", "SparseDegree", "SparsePairs", "SparseCover",
                         "SparseGraham", "SupportCredit", "VirtualStock", "VirtualDegree", 'VirtualGraham', 'OverlapBudget', 'BilateralBudget', 'CombinedBudget', 'MatchedBudget',
                         'ScaledBudget', 'QuarterBudget'):
            prefix = "Pentagon."
        if path.stem in ('ParityCharge', 'BilateralCharge', 'CombinedCharge', 'MatchedCharge',
                         'ScaledCharge', 'QuarterCharge'):
            names.extend(("" if name.startswith("row_") else "Row.") + name for name in
                         re.findall(r"^theorem\s+(\S+)", source, re.MULTILINE))
            continue
        names.extend(("Row." if (path.stem, name) in (("RowAsymmetric", "asymmetric"), ("OddFour", "sharp_four"))
                      else prefix) + name for name in re.findall(r"^theorem\s+(\S+)", source, re.MULTILINE))
    if names != RESULTS:
        raise ValueError(names)
    files.extend(HERE / name for name in ("verify_frontier.py", "dense_fan.py", "reserve_price.py",
                 "reserve_price.cpp", "reserve_census.py", "greedy_gap.py", "prism_seed.py",
                 "box_generate.py", "mixed_reserve.py", "mixed_plans.json", "blocked_rows.py",
                 "bilateral_check.py", "price_check.py", "pentagon_rows.py", "four_support.py",
                 "exterior_all.cpp", "exterior_census.py", "exterior_order.py", "five_pairs.py", "deep_cuts.py",
                 "tree_check.py", "star_prism.py", "nine_star.py", "path_profiles.py",
                 "reserve_cover.py", "reserve9_prefix.json", "TREE_PRODUCT.md"))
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
