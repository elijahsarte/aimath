"""AIMath Python-only gate: exact orbit coverage, no formal promotion."""
import sys
sys.dont_write_bytecode = True
from itertools import product
import hashlib
import json
from pathlib import Path
from orbit_checks import run
from critical_checks import run as critical_run
from fan_checks import run as fan_run
from completion_checks import run as completion_run
from degree_profile_checks import run as profile_run
from order8_checks import run as order8_run
from dense_checks import run as dense_run
from oddset_checks import run as oddset_run
from induction_checks import run as induction_run
from extension_certificate_checks import run as extension_run
from cut_checks import run as cut_run
from separator_checks import run as separator_run
from saturation_checks import run as saturation_run
from contraction_checks import run as contraction_run
from star_quotient_checks import run as star_run
from balanced_completion_checks import run as balanced_run
from batch_two_checks import run as batch_two_run
from block_induction_checks import run as block_induction_run
from safe_matching_checks import run as safe_matching_run
from fractional_extraction_checks import run as fractional_extraction_run
from residual_witness_checks import run as residual_witness_run
from joint_penalty_checks import run as joint_penalty_run
from strip_checks import run as strip_run
from critical_edge_checks import run as critical_edge_run
from batch_three_checks import run as batch_three_run
from tight_block_packing_checks import run as tight_block_packing_run
from parity_completion_checks import run as parity_completion_run
from port_orientation_checks import run as port_orientation_run
from pair_compression_checks import run as pair_compression_run
from near_tight_checks import run as near_tight_run
from exposed_matching_checks import run as exposed_matching_run
from paired_matching_checks import run as paired_matching_run
from batch_four_checks import run as batch_four_run
from core_extension_checks import run as core_extension_run
from low_cut_checks import run as low_cut_run
from quartic_profile_checks import run as quartic_profile_run
from quintic_profile_checks import run as quintic_profile_run
from quintic_orbit_checks import run as quintic_orbit_run
from quintic_completion_checks import run as quintic_completion_run
from full_incidence_checks import run as full_incidence_run
from batch_five_checks import run as batch_five_run
from low_realization_checks import run as low_realization_run
from balanced_factor_checks import run as balanced_factor_run
from linked_exposure_checks import run as linked_exposure_run
from simultaneous_exposure_checks import run as simultaneous_exposure_run
from kempe_closure_checks import run as kempe_closure_run
from star_rematch_checks import run as star_rematch_run
from batch_six_checks import run as batch_six_run
from paired_hall_checks import run as paired_hall_run
from hall_tree_checks import run as hall_tree_run
from hall_cut_checks import run as hall_cut_run
from hall_partition_checks import run as hall_partition_run
from hall_hypergraph_checks import run as hall_hypergraph_run
from hall_free_palette_checks import run as hall_free_palette_run
from hall_joint_packing_checks import run as hall_joint_packing_run
from balanced_star_quota_checks import run as balanced_star_quota_run
from balanced_partition_checks import run as balanced_partition_run
from swap_closed_partition_checks import run as swap_closed_partition_run
from kempe_radius_checks import run as kempe_radius_run
from palette_block_checks import run as palette_block_run
from palette_deficit_checks import run as palette_deficit_run
from batch_seven_checks import run as batch_seven_run
from palette_transversal_checks import run as palette_transversal_run
from quintic_r74_checks import run as quintic_r74_run
from quintic_r75_checks import run as quintic_r75_run
from quintic_r76_checks import run as quintic_r76_run
from quintic_r77_checks import run as quintic_r77_run
from quintic_r78_checks import run as quintic_r78_run
from quintic_r79_checks import run as quintic_r79_run
from quintic_r80_checks import run as quintic_r80_run
from quintic_r81_checks import run as quintic_r81_run
from quintic_r82_checks import run as quintic_r82_run
from quintic_r83_checks import run as quintic_r83_run
from quintic_r84_checks import run as quintic_r84_run
from quintic_r85_checks import run as quintic_r85_run
from quintic_r86_checks import run as quintic_r86_run
from quintic_r87_checks import run as quintic_r87_run
ROOT=Path(__file__).resolve().parent

def main():
    print('=== OVERFULL CONJECTURE R87 | PYTHON-ONLY ===',flush=True)
    old=json.loads((ROOT/'results/R01.json').read_text(encoding='utf-8'))
    if hashlib.sha256((ROOT/'overfull_checks.py').read_bytes().replace(b'\r\n',b'\n')).hexdigest()!=old['script_sha256']:
        raise RuntimeError('Original checker changed; explicit review required')
    rows=run()
    for a,b in zip(rows,old['orders'],strict=False):
        for ka,kb in [('labeled_graphs','labeled_graphs'),('eligible_labeled','eligible'),('colorable_labeled','colorable'),('overfull_labeled','overfull')]:
            if a[ka]!=b[kb]: raise RuntimeError(f'R01 cross-check differs at order {a["n"]}: {ka}')
    baseline=json.loads((ROOT/'results/R05.json').read_text(encoding='utf-8'))
    if rows!=baseline['orders'] or len(rows)!=8 or any(r['counterexamples'] for r in rows):
        raise RuntimeError('R05 coverage or witness check failed')
    print(f'[PYTHON PASS] {sum(r["eligible_representatives"] for r in rows):,} eligible isomorphism classes; {sum(r["eligible_labeled"] for r in rows):,} eligible labeled graphs covered through order 7; zero counterexamples. Not Lean-certified.',flush=True)
    critical_rows = critical_run()
    critical_baseline = json.loads((ROOT/'results/R06.json').read_text(encoding='utf-8'))
    if critical_rows != critical_baseline['orders']:
        raise RuntimeError('R06 structural verification differs from recorded results')
    for a,b in zip(rows,critical_rows,strict=True):
        if a['representatives'] != b['representatives']:
            raise RuntimeError('R06 structural coverage differs from verified orbit coverage')
    total = lambda key: sum(r[key] for r in critical_rows)
    print(f'[R06 PASS] {total("critical_representatives")} critical representatives; '
          f'{total("critical_eligible_representatives")} eligible critical representatives; '
          f'{total("critical_labeled"):,} labeled critical graphs; '
          f'{total("vizing_colorings_verified")} palette-upper-bound witnesses; '
          f'{total("deletion_colorings_verified")} deletion colorings; '
          f'{total("critical_edges_checked")} critical edge inequalities; '
          f'{total("support_deficiency_checks")} support deficiency identities. Not Lean-certified.',flush=True)

    fan_rows, boundary = fan_run()
    fan_baseline = json.loads((ROOT/'results/R07.json').read_text(encoding='utf-8'))
    if fan_rows != fan_baseline['orders'] or boundary != fan_baseline['boundary']:
        raise RuntimeError('R07 fan verification differs from recorded results')
    for a,b in zip(critical_rows,fan_rows,strict=True):
        if a['n'] != b['n'] or a['critical_representatives'] != b['critical'] or a['critical_edges_checked'] != b['deletion_colorings']:
            raise RuntimeError('R07 critical edge coverage differs from R06')
    total = lambda key: sum(r[key] for r in fan_rows)
    print(f'[R07 PASS] {total("deletion_colorings")} critical-edge deletion colorings; '
          f'{total("kempe_pairs")} alternating pairs and verified swaps; '
          f'{total("fans")} length-two fans and verified rotations; '
          f'{total("degree_two_orientations")} degree-two orientations; '
          f'{total("deficiency_equivalence_checks")} elementary support checks; '
          'Petersen-minus-vertex boundary passed separately. Not Lean-certified.',flush=True)

    double_rows, double_boundary = completion_run()
    double_baseline = json.loads((ROOT/'results/R08.json').read_text(encoding='utf-8'))
    if double_rows != double_baseline['orders'] or double_boundary != double_baseline['boundary']:
        raise RuntimeError('R08 regular completion verification differs from recorded results')
    for a,b,c in zip(rows,critical_rows,double_rows,strict=True):
        if a['n'] != c['n'] or a['representatives'] != c['representatives'] or b['critical_representatives'] != c['critical_doubles']:
            raise RuntimeError('R08 coverage differs from prior gates')
        if c['representatives'] != c['overfull_cut_witnesses']+c['integer_factorizations']+c['nonoverfull_noncolorable']:
            raise RuntimeError('R08 incomplete classification')
    total = lambda key: sum(r[key] for r in double_rows)
    print(f'[R08 PASS] {total("subset_identities"):,} subset identities; '
          f'{total("cut_pairs_checked"):,} doubled cut pairs; '
          f'{total("integer_factorizations"):,} integral factorizations; '
          f'{total("perfect_matchings_in_lifts"):,} perfect matchings in lifts; '
          f'{total("overfull_cut_witnesses")} odd-cut obstructions; '
          f'boundary: {double_boundary["unsafe_perfect_matchings"]}/{double_boundary["perfect_matchings"]} unsafe perfect matchings. Not Lean-certified.',flush=True)

    profile_rows, profile_boundary, subcubic = profile_run()
    profile_baseline=json.loads((ROOT/'results/R09.json').read_text(encoding='utf-8'))
    if (profile_rows,profile_boundary,subcubic)!=(profile_baseline['orders'],profile_baseline['boundary'],profile_baseline['subcubic_extension']):
        raise RuntimeError('R09 degree profile or subcubic coverage mismatch')
    for a,b in zip(profile_rows,critical_rows,strict=True):
        if a['n']!=b['n'] or a['critical']!=b['critical_representatives'] or a['parity_checks']!=b['critical_edges_checked']:
            raise RuntimeError('R09 critical coverage differs from R06')
    total=lambda key: sum(r[key] for r in profile_rows)
    print(f'[R09 PASS] {total("val_orientations")} adjacency orientations; '
          f'{total("threshold_degree_inequalities")} degree profile inequalities; '
          f'{total("charge_inequalities")} rational charge inequalities; '
          f'{subcubic["eligible_representatives"]} maximum-degree-three order-eight classes; '
          f'{subcubic["eligible_labeled"]:,} additional eligible labeled graphs covered. '
          'Not Lean-certified; all-degree exhaustive coverage remains order 7.',flush=True)

    order8, new_profiles=order8_run()
    dense=dense_run()
    expected=json.loads((ROOT/'results/R10.json').read_text(encoding='utf-8'))
    if (order8,new_profiles,dense)!=(expected['orders'],expected['critical_profile'],expected['dense']):
        raise RuntimeError('R10 exhaustive order-eight or dense construction mismatch')
    r3=next(r for r in order8 if r['delta']==3)
    for key in ('eligible_representatives','eligible_labeled','colorable_representatives','colorable_labeled','overfull_representatives','overfull_labeled'):
        if r3[key]!=subcubic[key]: raise RuntimeError('R09/R10 subcubic overlap mismatch: '+key)
    total8=sum(r['eligible_labeled'] for r in order8)
    print(f'[R10 PASS] {sum(r["representatives"] for r in order8):,} order-eight isomorphism classes; '
          f'{total8:,} eligible labeled order-eight graphs; '
          f'{total8+sum(r["eligible_labeled"] for r in rows):,} cumulative eligible labeled graphs through order eight; '
          f'{new_profiles["critical"]} order-eight critical classes; zero counterexamples. Not Lean-certified.',flush=True)

    odd_rows, odd_boundary, tight_example = oddset_run()
    odd_expected=json.loads((ROOT/'results/R11.json').read_text(encoding='utf-8'))
    if (odd_rows,odd_boundary,tight_example)!=(odd_expected['orders'],odd_expected['boundary'],odd_expected['tight_only_example']):
        raise RuntimeError('R11 odd-set or safe matching verification differs from recorded results')
    if len(odd_rows)!=9 or any(a['graphs']!=b['representatives'] for a,b in zip(odd_rows[:8],rows,strict=True)) or odd_rows[8]['graphs']!=sum(r['representatives'] for r in order8):
        raise RuntimeError('R11 graph coverage differs from R05/R10')
    if tight_example is None or odd_boundary['safe_matchings']!=0:
        raise RuntimeError('R11 obstruction missing')
    total=lambda key:sum(r[key] for r in odd_rows)
    print(f'[R11 PASS] {total("uncrossing_pairs"):,} tight-set pair checks; '
          f'{total("safe_color_classes"):,} safe color classes; '
          f'{total("all_matchings"):,} exhaustive matching checks through order seven; '
          f'{total("unsafe_tight_pass")} unsafe matchings satisfying every tight set; '
          f'boundary: {odd_boundary["safe_matchings"]}/{odd_boundary["saturating_matchings"]} safe degree-saturating matchings. Not Lean-certified.',flush=True)

    ind_rows, ind_limit = induction_run()
    ind_expected=json.loads((ROOT/'results/R12.json').read_text(encoding='utf-8'))
    if (ind_rows,ind_limit)!=(ind_expected['orders'],ind_expected['boundary']):
        raise RuntimeError('R12 induction coverage mismatch')
    for a in ind_rows:
        n=a['n']
        expected=odd_rows[n]['nonoverfull'] # includes ineligible positive-degree graphs
        # Every eligible representative was already classified by the R05/R10 gates.
        check_count=(rows[n]['eligible_representatives'] if n<8 else sum(r['eligible_representatives'] for r in order8))
        if a['eligible_nonoverfull']>min(expected,check_count) or a['eligible_nonoverfull']!=a['graphs_with_component_step']+a['graphs_without_tested_component_step'] or a['component_steps']!=a['extension_witnesses'] or a['component_steps']!=a['whole_graph_steps']+a['component_only_steps']:
            raise RuntimeError('R12 induction ledger inconsistent')
    total=lambda key:sum(r[key] for r in ind_rows)
    print(f'[R12 PASS] {total("matching_candidates"):,} matching candidates; {total("extension_witnesses"):,} component coloring extensions; {total("component_only_steps"):,} component-only steps; {total("graphs_without_tested_component_step")} graphs without a tested induction step. Not Lean-certified.',flush=True)

    ext_rows=extension_run()
    ext_expected=json.loads((ROOT/'results/R15.json').read_text(encoding='utf-8'))
    if ext_rows!=ext_expected['orders']:
        raise RuntimeError('R15 extension certificate ledger mismatch')
    for a,b in zip(ext_rows[:8],rows,strict=True):
        if a['representatives']!=b['representatives'] or a['eligible']!=b['eligible_representatives']:
            raise RuntimeError('R15 atlas coverage mismatch')
    if ext_rows[8]['representatives']!=sum(r['representatives'] for r in order8) or ext_rows[8]['eligible']!=sum(r['eligible_representatives'] for r in order8):
        raise RuntimeError('R15 order-eight coverage mismatch')
    for a,b in zip(ext_rows[1:],ext_rows[:-1],strict=True):
        if a['extension_maps']!=b['representatives']*(1<<(a['n']-1)):
            raise RuntimeError('R15 extension count mismatch')
    total=lambda key:sum(r[key] for r in ext_rows)
    print(f'[R15 PASS] {total("extension_maps"):,} explicit extension permutations; '
          f'{total("edge_transport_checks"):,} transported edges; {total("colorings"):,} proper colorings; '
          f'{total("overfull"):,} minimal overfull witnesses; {total("minimal_pair_bounds"):,} minimal pair inequalities. Not Lean-certified.',flush=True)

    cut_rows, cut_boundary, cut_gadget = cut_run()
    cut_expected=json.loads((ROOT/'results/R16.json').read_text(encoding='utf-8'))
    if (cut_rows,cut_boundary,cut_gadget)!=(cut_expected['orders'],cut_expected['boundary'],cut_expected['gadget']):
        raise RuntimeError('R16 cut compatibility ledger mismatch')
    if any(a['critical']!=b['critical_representatives'] for a,b in zip(cut_rows[:8],critical_rows,strict=True)) or cut_rows[8]['critical']!=new_profiles['critical']:
        raise RuntimeError('R16 critical coverage mismatch')
    if cut_gadget['smaller_obstruction_pairs']<1:
        raise RuntimeError('R16 nontrivial reduction control missing')
    total=lambda key:sum(r[key] for r in cut_rows)
    print(f'[R16 PASS] {total("critical")} critical representatives; '
          f'{total("bipartitions"):,} support bipartitions; {total("two_cuts")} two-edge cuts; '
          f'{total("gluing_witnesses")} explicit coloring glues; '
          f'{total("path_density_tests")} path-density and {total("edge_density_tests")} edge-density tests; '
          f'{cut_gadget["smaller_obstruction_pairs"]} nonoverfull gadget reduction pairs. Not Lean-certified.',flush=True)

    sep_rows, sep_boundaries, hall = separator_run()
    sep_expected=json.loads((ROOT/'results/R17.json').read_text(encoding='utf-8'))
    if (sep_rows,sep_boundaries,hall)!=(sep_expected['orders'],sep_expected['boundaries'],sep_expected['hall_profiles']):
        raise RuntimeError('R17 separator spectrum or Hall verification mismatch')
    if len(sep_rows)!=len(cut_rows) or any(a['critical']!=b['critical'] or a['graphs']!=b['graphs'] for a,b in zip(sep_rows,cut_rows,strict=True)):
        raise RuntimeError('R17 critical and control coverage differs from R16')
    if any(a['critical_nonoverfull_separations'] for a in sep_rows) or any(not a['critical_nonoverfull_separations'] for a in sep_boundaries):
        raise RuntimeError('R17 boundary coverage mismatch')
    total=lambda key:sum(r[key] for r in sep_rows)
    print(f'[R17 PASS] {total("separations"):,} vertex separations; '
          f'{total("spectrum_witnesses"):,} terminal-overlap witnesses; '
          f'{total("compatible_pairs"):,} verified palette glues; '
          f'{total("critical_separations")} critical separations; '
          f'{total("saturated_interiors")} saturated-interior separations; '
          f'{hall:,} abstract Hall profiles; '
          f'{sum(r["critical_nonoverfull_separations"] for r in sep_boundaries)} nonoverfull boundary separations. Not Lean-certified.',flush=True)

    verify_saturation(odd_rows)
    verify_contraction(odd_rows)
    verify_star_quotients(odd_rows)
    verify_balanced_completion(odd_rows)
    verify_batch_two()
    verify_block_induction(ind_rows, ext_rows)
    verify_safe_matching(ext_rows)
    verify_fractional_extraction(ext_rows)
    verify_residual_witnesses(ext_rows)
    verify_joint_penalty(ext_rows)
    verify_strip(ext_rows)
    verify_critical_edges(ext_rows)
    verify_batch_three()
    verify_tight_block_packing(odd_rows)
    verify_parity_completion(odd_rows)
    verify_port_orientation(odd_rows)
    verify_pair_compression(odd_rows)
    verify_near_tight(odd_rows)
    verify_exposed_matching(odd_rows)
    verify_paired_matching(odd_rows)
    verify_batch_four()
    verify_core_extensions()
    verify_low_cut(ext_rows)
    verify_quartic_profiles()
    verify_quintic_profiles()
    verify_quintic_orbits()
    verify_quintic_completion()
    verify_full_incidence()
    verify_batch_five()
    verify_low_realization()
    verify_balanced_factor()
    verify_linked_exposure()
    verify_simultaneous_exposure()
    verify_kempe_closure()
    verify_star_rematch()
    verify_batch_six()
    verify_paired_hall()
    verify_hall_tree()
    verify_hall_cut()
    verify_hall_partition()
    verify_hall_hypergraph()
    verify_hall_free_palette()
    verify_hall_joint_packing()
    verify_balanced_star_quota()
    verify_balanced_partition()
    verify_swap_closed_partition()
    verify_kempe_radius()
    verify_palette_blocks()
    verify_palette_deficits()
    verify_batch_seven()
    verify_r72_sum_repair()
    verify_palette_transversals()
    verify_quintic_r74()
    verify_quintic_r75()
    verify_quintic_r76()
    verify_quintic_r77()
    verify_quintic_r78()
    verify_quintic_r79()
    verify_quintic_r80()
    verify_quintic_r81()
    verify_quintic_r82()
    verify_quintic_r83()
    verify_quintic_r84()
    verify_quintic_r85()
    verify_quintic_r86()
    verify_quintic_r87()

def verify_saturation(odd_rows):
    sat_rows, sat_fixed, sat_boundary, sharp = saturation_run()
    sat_expected=json.loads((ROOT/'results/R18.json').read_text(encoding='utf-8'))
    if (sat_rows,sat_fixed,sat_boundary,sharp)!=(sat_expected['orders'],sat_expected['fixed_palettes'],sat_expected['boundaries'],sat_expected['sharp_examples']):
        raise RuntimeError('R18 saturation verification ledger mismatch')
    if len(sat_rows)!=9 or any(a['graphs']!=b['graphs'] or a['nonoverfull']!=b['nonoverfull'] for a,b in zip(sat_rows,odd_rows,strict=True)):
        raise RuntimeError('R18 coverage differs from R11')
    for a in sat_rows+sat_fixed+sat_boundary:
        if a['addition_tests']!=a['blocked']+a['allowed'] or a['nonoverfull']!=a['saturated_extensions'] or a['saturated_extensions']!=a['deficiency_bounds']:
            raise RuntimeError('R18 incomplete ledger')
    if any(a['coloring_witnesses']!=a['nonoverfull'] for a in sat_rows+sat_fixed) or sharp!=40:
        raise RuntimeError('R18 coloring or sharpness coverage')
    total=lambda key:sum(r[key] for r in sat_rows)
    print(f'[R18 PASS] {total("addition_tests"):,} edge-addition equivalences; '
          f'{total("saturated_extensions"):,} saturated extensions; '
          f'{total("deficient_blocks"):,} maximal tight blocks; '
          f'{total("greedy_added"):,} safe edge additions; '
          f'{sum(r["saturated_extensions"] for r in sat_fixed)} additional fixed-palette controls; '
          f'{sharp} sharpness constructions; two non-overfull boundary controls. Not Lean-certified.',flush=True)

def verify_contraction(odd_rows):
    con_rows, con_boundaries, controls = contraction_run()
    expected=json.loads((ROOT/'results/R19.json').read_text(encoding='utf-8'))
    if (con_rows,con_boundaries,controls)!=(expected['orders'],expected['boundaries'],expected['multigraph_controls']):
        raise RuntimeError('R19 contraction ledger mismatch')
    if len(con_rows)!=9 or any(a['n']!=b['n'] or a['graphs']!=b['graphs'] or a['nonoverfull']!=b['nonoverfull'] or a['proper_tight']>b['tight_sets'] for a,b in zip(con_rows,odd_rows,strict=True)):
        raise RuntimeError('R19 coverage differs from R11')
    for a in con_rows+con_boundaries:
        if a['proper_tight']!=a['simple_contractions']+a['parallel_contractions'] or a['proper_tight']!=a['degree_identities'] or a['proper_tight']>a['glues']+a['inside_obstructions']+a['quotient_obstructions']:
            raise RuntimeError('R19 incomplete contraction coverage')
    if any(a['glues']!=a['proper_tight'] or a['restrictions']!=a['glues'] for a in con_rows) or controls!=4096:
        raise RuntimeError('R19 coloring equivalence coverage')
    if not con_boundaries[1]['inside_obstructions'] or not con_boundaries[2]['quotient_obstructions']:
        raise RuntimeError('R19 obstruction controls missing')
    total=lambda key:sum(r[key] for r in con_rows)
    print(f'[R19 PASS] {total("proper_tight"):,} proper tight-set contractions; '
          f'{total("parallel_contractions"):,} parallel-edge quotients; '
          f'{total("expanded_odd_sets")+total("external_odd_sets"):,} odd-set slack checks; '
          f'{total("glues"):,} explicit coloring glues and restrictions; '
          f'{total("small_contractions"):,} small quotient factorizations; '
          f'{controls:,} independent four-vertex multigraph controls; '
          'both noncolorability obstruction directions checked. Not Lean-certified.',flush=True)

def verify_star_quotients(odd_rows):
    rows,boundaries,controls,rejected,example=star_run()
    expected=json.loads((ROOT/'results/R20.json').read_text(encoding='utf-8'))
    if (rows,boundaries,controls,rejected,example)!=(expected['orders'],expected['boundaries'],expected['controls'],expected['rejected'],expected['example']):
        raise RuntimeError('R20 star quotient ledger mismatch')
    prior=json.loads((ROOT/'results/R19.json').read_text(encoding='utf-8'))
    if len(rows)!=9 or any(a['n']!=b['n'] or a['graphs']!=b['graphs'] or a['nonoverfull']!=b['nonoverfull'] or a['proper_tight']!=c['proper_tight'] or a['quotients']!=a['proper_tight'] for a,b,c in zip(rows,odd_rows,prior['orders'],strict=True)):
        raise RuntimeError('R20 graph and contraction coverage differs from R11/R19')
    if len(boundaries)!=3 or any(a['proper_tight']!=b['proper_tight'] or a['exact_fallback_obstruction']!=b['quotient_obstructions'] for a,b in zip(boundaries,prior['boundaries'],strict=True)):
        raise RuntimeError('R20 boundary obstruction mismatch')
    for a in rows+boundaries+[controls]+example:
        if a['quotients']!=a['fixed_color_extensions']+a['fixed_color_failures'] or a['fixed_color_failures']!=a['exact_fallback_colorable']+a['exact_fallback_obstruction'] or not a['degree_sufficient']<=a['structural_sufficient']<=a['fixed_color_extensions'] or not a['cyclic_recolorings']<=a['cyclic_deficiency_cases']<=a['quotients']:
            raise RuntimeError('R20 incomplete extension ledger')
    if controls['graphs']!=64*3**4 or controls['nonoverfull']!=controls['quotients'] or controls['graphs']!=controls['quotients']+rejected or any(a['exact_fallback_obstruction'] for a in rows+[controls]) or example[0]['exact_fallback_colorable']!=1 or example[1]['fixed_color_extensions']!=1:
        raise RuntimeError('R20 control coverage or coloring mismatch')
    total=lambda key:sum(r[key] for r in rows)
    print(f'[R20 PASS] {total("quotients"):,} actual tight-set quotients; '
          f'{total("hall_subsets"):,} exact Hall subset tests; '
          f'{total("structural_sufficient"):,} coloring-independent sufficient cases; '
          f'{total("fixed_color_failures")} fixed-color failures repaired by exact recoloring; '
          f'{total("cyclic_deficiency_cases")} cyclic deficiency extensions; '
          f'{controls["graphs"]:,} star-multigraph controls ({controls["quotients"]:,} non-overfull positive-palette); '
          f'{controls["cyclic_deficiency_cases"]} control deficiency extensions; '
          f'{sum(r["exact_fallback_obstruction"] for r in boundaries)} genuine boundary quotient obstructions. Not Lean-certified.',flush=True)

def verify_balanced_completion(odd_rows):
    rows,controls,examples,boundary=balanced_run()
    expected=json.loads((ROOT/'results/R21.json').read_text(encoding='utf-8'))
    if (rows,controls,examples,boundary)!=(expected['orders'],expected['controls'],expected['examples'],expected['boundary']):
        raise RuntimeError('R21 balanced completion ledger mismatch')
    if len(rows)!=9 or any(a['n']!=b['n'] or a['graphs']!=b['graphs'] or a['nonoverfull']!=b['nonoverfull'] for a,b in zip(rows,odd_rows,strict=True)):
        raise RuntimeError('R21 coverage differs from R11')
    for a in rows+[controls]:
        if a['balanced_colorings']!=a['nonoverfull'] or a['completions']!=a['balanced_colorings'] or a['direct_simple_completions']>a['direct_two_completions'] or a['exact_deficiency_completions']>a['simple_completions'] or a['direct_odd_cuts']!=a['direct_two_completions']*(1<<(a['n']+1)) or a['direct_one_odd_cuts']!=a['direct_one_completions']*(1<<a['n']):
            raise RuntimeError('R21 completion coverage mismatch')
    if len(examples)!=2 or not examples[0]['swaps'] or examples[1]['direct_simple_completions']!=1 or boundary['direct_one_simple']!=1 or boundary['balanced_colorings']!=0:
        raise RuntimeError('R21 control coverage mismatch')
    total=lambda key:sum(r[key] for r in rows)
    print(f'[R21 PASS] {total("balanced_colorings"):,} balanced colorings and regular completions; '
          f'{total("swaps"):,} alternating swaps; {total("missing_incidence_edges"):,} labeled deficiency incidences; '
          f'{total("simple_completions"):,} simple colored completions; '
          f'{total("direct_one_completions"):,} direct one-vertex completions; {total("direct_two_completions"):,} direct two-vertex completions; '
          f'{total("direct_one_odd_cuts")+total("direct_odd_cuts"):,} independent odd-cut checks; '
          f'{controls["graphs"]} fixed-palette controls; noncolorable regular boundary preserved. Not Lean-certified.',flush=True)

def verify_batch_two():
    controls = batch_two_run()
    expected = json.loads((ROOT/'results/R22.json').read_text(encoding='utf-8'))
    if controls != expected['controls'] or controls['eligible'] != controls['colorings'] + controls['overfull']:
        raise RuntimeError('R22 independent control ledger mismatch')
    print('[R22 PASS] '+json.dumps(controls,sort_keys=True)+'; Lean certification requires full gate.',flush=True)

def verify_block_induction(ind_rows, ext_rows):
    rows, unresolved, controls, boundary = block_induction_run()
    expected = json.loads((ROOT/'results/R24.json').read_text(encoding='utf-8'))
    if (rows,unresolved,controls,boundary)!=(expected['orders'],expected['previously_unresolved'],expected['controls'],expected['boundary']):
        raise RuntimeError('R24 block induction ledger mismatch')
    if len(rows)!=7 or len(ext_rows)!=9 or len(ind_rows)!=7:
        raise RuntimeError('R24 coverage length mismatch')
    for a,b in zip(rows,ind_rows,strict=True):
        n=a['n']
        if n!=b['n'] or any(a[key]!=b[key] for key in ('eligible_nonoverfull','matching_candidates','component_steps','graphs_with_component_step')) or a['previously_unresolved']!=b['graphs_without_tested_component_step'] or a['eligible_nonoverfull']!=ext_rows[n]['colorings']:
            raise RuntimeError('R24 coverage differs from R12/R15')
    for a in rows+controls+[boundary]:
        if not a['component_steps']<=a['block_steps']<=a['bipartite_steps']<=a['safe']<=a['degree_saturating']<=a['matching_candidates'] or a['density_equivalences']!=a['degree_saturating'] or a['safe']+a['overfull_residual']!=a['degree_saturating'] or a['extra_witnesses']!=a['bipartite_steps']-a['component_steps'] or a['block_only_steps']!=a['block_steps']-a['component_steps'] or a['bipartite_only_steps']!=a['bipartite_steps']-a['block_steps']:
            raise RuntimeError('R24 candidate ledger inconsistent')
    if len(unresolved)!=sum(r['previously_unresolved'] for r in rows) or len({(u['n'],u['mask']) for u in unresolved})!=len(unresolved) or any(not u['extended'] for u in unresolved) or any(r['graphs_without_step'] or r['recovered']!=r['previously_unresolved'] or r['graphs_with_bipartite_step']!=r['eligible_nonoverfull'] for r in rows):
        raise RuntimeError('R24 recovery ledger inconsistent')
    if len(controls)!=2 or controls[0]['block_only_steps']!=1 or controls[1]['bipartite_only_steps']!=1 or boundary['safe']!=0 or boundary['degree_saturating']!=8:
        raise RuntimeError('R24 nontrivial controls missing')
    total=lambda key:sum(r[key] for r in rows)
    print(f'[R24 PASS] {total("matching_candidates"):,} matching candidates; '
          f'{total("density_equivalences"):,} block density equivalences; '
          f'{total("block_only_steps")} block-only and {total("bipartite_only_steps")} additional bipartite steps; '
          f'{total("extra_witnesses")} explicit new coloring witnesses; '
          f'{total("recovered")}/{total("previously_unresolved")} former unresolved representatives recovered; '
          f'{total("graphs_with_bipartite_step"):,} eligible non-overfull representatives with a step; '
          'two higher-palette controls and Petersen boundary passed. Not Lean-certified.',flush=True)

def verify_safe_matching(ext_rows):
    rows,boundary,exceptions=safe_matching_run()
    expected=json.loads((ROOT/'results/R25.json').read_text(encoding='utf-8'))
    if (rows,boundary,exceptions)!=(expected['orders'],expected['boundary'],expected['exceptions']):
        raise RuntimeError('R25 weighted matching ledger mismatch')
    if len(rows)!=7 or len(ext_rows)!=9:
        raise RuntimeError('R25 coverage length mismatch')
    prior=json.loads((ROOT/'results/R24.json').read_text(encoding='utf-8'))['orders']
    for a,b in zip(rows,prior,strict=True):
        n=a['n']
        if n!=b['n'] or a['graphs']!=a['eligible_nonoverfull'] or a['graphs']!=ext_rows[n]['colorings'] or a['graphs']!=b['graphs_with_bipartite_step'] or a['full_matching_checks']!=(b['matching_candidates'] if n<=7 else 0):
            raise RuntimeError('R25 coverage differs from R15/R24')
        if a['odd_constraints']!=a['graphs']*(1<<(n-1)) or a['odd_constraints']!=sum(a[key] for key in ('automatic','dominated','complement','tight','soft')) or not a['guaranteed']<=a['optimizer_safe']<=a['all_safe'] or a['all_safe']+a['no_safe']!=a['graphs'] or a['optimizer_safe']+a['optimizer_unsafe']!=a['graphs'] or a['all_safe']!=a['optimizer_safe']+a['fallback_safe'] or a['explicit_colorings']!=a['graphs'] or a['induction_steps']!=a['graphs']:
            raise RuntimeError('R25 matching ledger inconsistent')
    if len(exceptions)!=sum(a['graphs']-a['guaranteed'] for a in rows) or len({(a['n'],a['mask']) for a in exceptions})!=len(exceptions) or any(a['guaranteed'] or a['average_numerator']<a['k']*a['denominator'] for a in exceptions):
        raise RuntimeError('R25 exception ledger mismatch')
    if boundary['no_safe']!=1 or boundary['guaranteed'] or boundary['fallback_matchings']!=134 or boundary['full_matching_checks']!=134 or boundary['all_safe']:
        raise RuntimeError('R25 noncolorable boundary mismatch')
    total=lambda key:sum(r[key] for r in rows)
    print(f'[R25 PASS] {total("optimizer_safe"):,}/{total("graphs"):,} safe matchings selected without input coloring; '
          f'{total("guaranteed"):,} guaranteed by weighted slack bound; {len(exceptions)} exceptions resolved by optimum; '
          f'{total("odd_constraints"):,} odd constraints reduced; {total("dp_states"):,} matching DP states; '
          f'{total("full_matching_checks"):,} exhaustive independent matching checks through order seven; '
          f'{total("explicit_colorings"):,} verified extensions; Petersen boundary rejected. Not Lean-certified.',flush=True)

def verify_fractional_extraction(ext_rows):
    result=fractional_extraction_run()
    expected=json.loads((ROOT/'results/R26.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R26 fractional extraction ledger mismatch')
    rows=result['orders']; prior=json.loads((ROOT/'results/R25.json').read_text(encoding='utf-8'))['orders']
    if len(rows)!=7 or len(ext_rows)!=9 or len(prior)!=7:
        raise RuntimeError('R26 coverage length mismatch')
    for a,b in zip(rows,prior,strict=True):
        n=a['n']
        if n!=b['n'] or a['graphs']!=ext_rows[n]['colorings'] or a['graphs']!=b['graphs'] or a['old_guarantee']!=b['guaranteed'] or a['odd_rows']!=b['odd_constraints'] or a['max_dp_states']!=b['dp_states']:
            raise RuntimeError('R26 coverage differs from R15/R25')
        if a['extractions']!=a['graphs'] or a['degree_rows']!=n*a['graphs'] or a['new_guarantee']!=a['graphs'] or a['safe_minimum']!=a['graphs'] or a['unsafe_minimum'] or a['new_only']!=a['new_guarantee']-a['old_guarantee'] or a['nonconstant']!=a['improved_average']:
            raise RuntimeError('R26 inconsistent extraction or guarantee ledger')
    old_exceptions=json.loads((ROOT/'results/R25.json').read_text(encoding='utf-8'))['exceptions']
    if [(x['n'],x['k'],x['mask']) for x in result['exceptions']]!=[(x['n'],x['k'],x['mask']) for x in old_exceptions] or any(not x['new'] or x['old'] or not x['safe'] for x in result['exceptions']):
        raise RuntimeError('R26 old exceptions not all recovered')
    if len(result['controls'])!=4 or any(r['graphs']!=40 or r['eligible']!=40 or r['new_guarantee']!=40 for r in result['controls']) or len(result['targeted'])!=3 or [r['new'] for r in result['targeted']]!=[True,True,False] or result['boundary_witness']['new'] or result['boundary_witness']['safe']:
        raise RuntimeError('R26 control coverage or boundary mismatch')
    total=lambda key:sum(r[key] for r in rows)
    print(f'[R26 PASS] {total("extractions"):,} exact fractional extractions; '
          f'{total("odd_rows"):,} odd-set inequalities; {total("edge_rows"):,} edge and {total("degree_rows"):,} degree rows; '
          f'{total("maximum_checks"):,} independent face-matching checks; {total("improved_average"):,} strict average improvements; '
          f'{total("new_guarantee"):,}/{total("graphs"):,} sufficient guarantees, all {total("new_only")} R25 exceptions recovered; '
          '160 sampled eligible controls, three targeted controls and Petersen boundary. Not Lean-certified.',flush=True)

def verify_residual_witnesses(ext_rows):
    result=residual_witness_run()
    expected=json.loads((ROOT/'results/R27.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R27 structural witness ledger mismatch')
    rows=result['orders']; prior=json.loads((ROOT/'results/R25.json').read_text(encoding='utf-8'))['orders']
    if len(rows)!=7 or len(ext_rows)!=9 or len(prior)!=7:
        raise RuntimeError('R27 coverage length mismatch')
    for a,b in zip(rows,prior,strict=True):
        n=a['n']
        if n!=b['n'] or a['graphs']!=ext_rows[n]['colorings'] or a['graphs']!=b['graphs'] or a['odd_sets']!=b['odd_constraints'] or a['old_soft']!=b['soft'] or a['old_guarantee']!=b['guaranteed'] or a['dp_states']!=b['dp_states']:
            raise RuntimeError('R27 coverage differs from R15/R25')
        if a['odd_sets']!=sum(a[key] for key in ('capacity','saturation','pair_bound','separator','candidates')) or a['candidates']!=a['dominated']+a['retained'] or a['new_guarantee']!=a['graphs'] or a['selected_safe']!=a['graphs'] or a['minimal_witnesses']!=a['connectivity_checks'] or a['packing_checks']!=a['saturated'] or a['overlap_checks']!=a['odd_intersections']+a['disjoint_pairs']:
            raise RuntimeError('R27 witness ledger inconsistent')
        if n<=7 and a['matching_checks']!=b['full_matching_checks']+a['graphs']:
            raise RuntimeError('R27 exhaustive matching coverage mismatch')
    old_exceptions=json.loads((ROOT/'results/R25.json').read_text(encoding='utf-8'))['exceptions']
    if [(x['n'],x['k'],x['mask']) for x in result['examples']]!=[(x['n'],x['k'],x['mask']) for x in old_exceptions] or any(not x['safe'] or x['new_mean'][0]>=x['new_mean'][1] for x in result['examples']):
        raise RuntimeError('R27 former equality cases not recovered')
    controls=result['controls']; boundary=result['boundary']
    if len(controls)!=2 or controls[0]['metrics']['odd_intersections']<1 or controls[1]['metrics']['minimal_witnesses']<1 or any(not c['witness']['safe'] for c in controls) or boundary['selected_safe'] or boundary['new_guarantee'] or boundary['matching_checks']!=135 or boundary['saturated']!=9 or boundary['unsafe']!=9 or any(v<=0 for v in result['uncrossing_identities'].values()):
        raise RuntimeError('R27 boundary or nontrivial controls missing')
    total=lambda key:sum(r[key] for r in rows)
    print(f'[R27 PASS] {total("graphs"):,} graph-only sufficient guarantees and safe selections; '
          f'{total("old_soft"):,} -> {total("new_soft"):,} soft constraints; '
          f'{total("pair_bound"):,} pair-pruned and {total("separator")} separator-pruned sets; '
          f'{total("matching_checks"):,} matching checks, {total("saturated"):,} degree-saturating; '
          f'{total("minimal_witnesses"):,} minimal residual witnesses, {total("pair_checks"):,} pair inequalities; '
          f'{total("overlap_checks")} minimal-witness pair checks, two targeted controls, '
          f'{sum(result["uncrossing_identities"].values())} additional uncrossing identities and Petersen boundary. Not Lean-certified.',flush=True)

def verify_joint_penalty(ext_rows):
    result=joint_penalty_run()
    expected=json.loads((ROOT/'results/R28.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R28 joint penalty ledger mismatch')
    rows=result['orders']; prior=json.loads((ROOT/'results/R27.json').read_text(encoding='utf-8'))['orders']
    if len(rows)!=7 or len(prior)!=7 or len(ext_rows)!=9:
        raise RuntimeError('R28 coverage length mismatch')
    for a,b in zip(rows,prior,strict=True):
        n=a['n']
        if n!=b['n'] or a['graphs']!=b['graphs'] or a['graphs']!=ext_rows[n]['colorings'] or a['soft']!=b['new_soft'] or a['old_guarantee']!=b['new_guarantee']:
            raise RuntimeError('R28 coverage differs from R15/R27')
        if a['conditional_queries']!=a['soft'] or a['conditional_queries']!=a['impossible_rows']+a['feasible_rows'] or a['old_guarantee']>a['analytic_guarantee'] or a['analytic_guarantee']>a['exact_guarantee'] or a['exact_guarantee']!=a['graphs'] or a['selected_safe']!=a['graphs']:
            raise RuntimeError('R28 conditional optimization ledger inconsistent')
        if a['exhaustive_graphs']!=(a['graphs'] if n<=7 else 0) or a['independent_rows']!=(a['soft'] if n<=7 else 0):
            raise RuntimeError('R28 independent matching coverage mismatch')
    controls=result['controls']; boundary=result['boundary_witness']
    if len(controls)!=7 or any(not c['witness']['safe'] for c in controls) or any(c['metrics']['new_only']!=1 or not c['witness']['guarantee'] for c in controls[-2:]) or controls[-1]['witness']['exact'] is not None or controls[3]['witness']['exact']!='3/2' or boundary['safe'] or boundary['guarantee'] or boundary['exact']!='1':
        raise RuntimeError('R28 stronger joint controls or boundary missing')
    total=lambda key:sum(r[key] for r in rows)
    print(f'[R28 PASS] {total("graphs"):,} graph-only guarantees; '
          f'{total("joint_pairs"):,} joint row pairs; {total("analytic_stronger")} strict analytic threshold improvements; '
          f'{total("conditional_queries"):,} conditioned optimizations, {total("impossible_rows"):,} impossible rows, '
          f'{total("conditional_states"):,} DP states; {total("all_face_safe"):,} graphs with only safe face matchings; '
          f'{total("matching_checks"):,} matching checks, {total("independent_rows")} independently exhaustive row optima; '
          'seven targeted controls (two new joint-only guarantees), Petersen boundary. Not Lean-certified.',flush=True)

def verify_strip(ext_rows):
    result=strip_run()
    expected=json.loads((ROOT/'results/R29.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R29 strip catalog ledger mismatch')
    catalog=result['catalog']; small=result['small']; pruning=result['pruning']; extensions=result['extensions']
    if len(ext_rows)!=9 or len(small)!=9 or len(pruning)!=7 or [a['n'] for a in catalog]!=[9,11]:
        raise RuntimeError('R29 coverage length mismatch')
    for a in pruning:
        n=a['n']
        if a['graphs']!=ext_rows[n]['representatives']-(n//2+1) or a['empty']!=a['empty_colorings'] or a['empty']>a['shrunk']:
            raise RuntimeError('R29 atlas pruning coverage mismatch')
    profile=json.loads((ROOT/'results/R09.json').read_text(encoding='utf-8'))['subcubic_extension']
    if small[8]['graphs']!=profile['representatives'] or any(a['graphs']!=a['colorable']+a['overfull'] or a['core'] for a in small):
        raise RuntimeError('R29 subcubic small-order coverage mismatch')
    if [a['canonical_patterns'] for a in catalog]!=[1,2] or any(a['configurations']!=a['independent_count'] or a['critical_nonoverfull']!=sum(p['multiplicity'] for p in a['patterns']) for a in catalog):
        raise RuntimeError('R29 critical catalog coverage mismatch')
    if len(result['controls'])!=3 or any(not a['blocked'] or not a['good'] for a in result['controls']) or len(extensions)!=5 or any(a['graphs']!=a['verified_extensions'] or a['graphs']!=sum(a['first_'+k] for k in ('good','core','density','degree')) or a['matchings']!=sum(a[k] for k in ('good','core','density','degree')) for a in extensions):
        raise RuntimeError('R29 matching-strip control coverage mismatch')
    if len(result['pruning_controls'])!=6 or any(a['remaining'] for a in result['pruning_controls']):
        raise RuntimeError('R29 general-order pruning controls missing')
    tot=lambda rows,key:sum(a[key] for a in rows)
    print(f'[R29 PASS] {tot(catalog,"configurations"):,} degree-profile configurations; '
          f'{tot(catalog,"canonical_patterns")} nonoverfull critical patterns; '
          f'{tot(catalog,"independent_matching_checks"):,} independent matching checks; '
          f'{tot(catalog,"deletion_checks"):,} deletion checks; '
          f'{tot(extensions,"graphs")} degree-four extensions, {tot(extensions,"first_core")} first safe selections blocked by a core; '
          f'{tot(extensions,"matchings"):,} extension matching checks; '
          f'{tot(pruning,"graphs"):,} general support pruning checks, {tot(pruning,"empty"):,} empty supports; '
          'six larger block controls. Not Lean-certified.',flush=True)

def verify_critical_edges(ext_rows):
    result=critical_edge_run()
    expected=json.loads((ROOT/'results/R30.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R30 critical-edge and combined-penalty ledger mismatch')
    prior=json.loads((ROOT/'results/R29.json').read_text(encoding='utf-8'))
    pruning=result['pruning']; strip=result['strip']
    if len(ext_rows)!=9 or len(pruning)!=7 or len(strip)!=10:
        raise RuntimeError('R30 coverage length mismatch')
    for a,b in zip(pruning,prior['pruning'],strict=True):
        n=a['n']
        if n!=b['n'] or a['graphs']!=b['graphs'] or a['graphs']!=ext_rows[n]['representatives']-(n//2+1) or a['old_empty']!=b['empty'] or a['critical_preserved']!=b['critical_preserved'] or a['colorability_checks']!=a['graphs'] or not a['old_empty']<=a['local_empty']<=a['new_empty']:
            raise RuntimeError('R30 pruning coverage or preservation mismatch')
    for a,b in zip([r for r in strip if r['added']==1],prior['extensions'],strict=True):
        if any(a[key]!=b[key] for key in ('n','base_order','pattern','graphs','matchings','good')) or a['core_blocked']!=b['core']:
            raise RuntimeError('R30 single-edge extension coverage differs from R29')
    if any(a['graphs']!=a['extensions'] or a['graphs']!=a['selected_good'] or a['graphs']!=a['optimum_lt_one'] or a['good']+a['core_blocked']!=a['safe'] or a['reachable_cores']>a['cores'] or a['guaranteed']>a['optimum_lt_one'] for a in strip) or any(a['graphs']!=12 for a in strip if a['added']==2):
        raise RuntimeError('R30 combined objective or control coverage mismatch')
    total=lambda rows,key:sum(a[key] for a in rows)
    if not result['examples'] or total(pruning,'closure_deleted')==0 or total(strip,'guaranteed')>=total(strip,'graphs'):
        raise RuntimeError('R30 strict-improvement controls missing')
    print(f'[R30 PASS] {total(pruning,"graphs"):,} critical-edge pruning checks; '
          f'{total(pruning,"new_empty")-total(pruning,"old_empty"):,} additional empty supports; '
          f'{total(pruning,"closure_deleted")} forced-closure edge deletions; {total(pruning,"critical_preserved")} preserved critical cores; '
          f'{total(strip,"graphs")} degree-four extension controls, {total(strip,"guaranteed")} strict combined guarantees, '
          f'{total(strip,"selected_good")} optimized core-free selections; {total(strip,"matchings"):,} independent matching checks. Not Lean-certified.',flush=True)

def verify_batch_three():
    result=batch_three_run()
    expected=json.loads((ROOT/'results/R31.json').read_text(encoding='utf-8'))
    if result!=expected or any(v<=0 for v in result.values()):
        raise RuntimeError('R31 third-batch exact control mismatch')
    print('[R31 PASS] '+json.dumps(result,sort_keys=True)+'; Lean certification requires full gate.',flush=True)

def verify_tight_block_packing(odd_rows):
    result=tight_block_packing_run()
    expected=json.loads((ROOT/'results/R33.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R33 disjoint tight block packing ledger mismatch')
    prior=json.loads((ROOT/'results/R18.json').read_text(encoding='utf-8'))
    rows=result['orders']; fixed=result['fixed']
    if len(rows)!=9 or len(fixed)!=9 or len(odd_rows)!=9:
        raise RuntimeError('R33 coverage length mismatch')
    for a,b,c in zip(rows,prior['orders'],odd_rows,strict=True):
        if a['n']!=b['n'] or a['n']!=c['n'] or a['graphs']!=b['graphs'] or a['graphs']!=c['graphs'] or a['nonoverfull']!=c['nonoverfull']:
            raise RuntimeError('R33 atlas coverage differs from R11/R18')
    for group,reference in [(rows,prior['orders']),(fixed,prior['fixed_palettes'])]:
        for a,b in zip(group,reference,strict=True):
            if any(a[x]!=b[y] for x,y in [('n','n'),('graphs','graphs'),('nonoverfull','nonoverfull'),('eligible','eligible_nonoverfull'),('saturated','saturated_extensions'),('additions','greedy_added'),('blocks','deficient_blocks'),('maximal_pairs','block_pairs')]):
                raise RuntimeError('R33 saturation coverage differs from R18')
            if a['representatives']!=a['blocks'] or a['glues']!=a['quotient_checks'] or a['restrictions']!=a['quotient_checks'] or a['inside_obstructions'] or a['quotient_obstructions'] or a['packing_checks']!=a['eligible']:
                raise RuntimeError('R33 contraction coverage mismatch')
    if len(result['boundary'])!=2 or any(a['inside_obstructions']!=1 or a['glues'] for a in result['boundary']):
        raise RuntimeError('R33 boundary obstruction not preserved')
    if result['control']['metrics']['simultaneous_quotients']!=1 or result['control']['metrics']['glues']!=1 or result['high_r']['metrics']['high_r_singletons']!=1:
        raise RuntimeError('R33 new structural controls missing')
    if [a['profiles'] for a in result['reserve']]!=[3,27,486,17496] or any(a['strict_budget']!=a['positive'] for a in result['reserve']):
        raise RuntimeError('R33 reserve profile coverage mismatch')
    total=lambda k:sum(a[k] for a in rows)
    print(f'[R33 PASS] {total("saturated"):,} saturated extensions; {total("representatives"):,} disjoint tight representatives; '
          f'{total("overlapping_pairs"):,} overlapping pairs and {total("subtraction_steps"):,} uncrossing subtractions; '
          f'{total("complement_bounds"):,} complement bounds ({total("strict_complement_bounds")} strictly stronger); '
          f'{total("glues"):,} simultaneous-family coloring glues; {total("quotient_odd_rows"):,} quotient odd rows; '
          f'{sum(a["profiles"] for a in result["reserve"]):,} reserve profiles; 261 fixed-palette controls, '
          'two structural controls and two noncolorable boundaries. Not Lean-certified.',flush=True)

def verify_parity_completion(odd_rows):
    result=parity_completion_run()
    expected=json.loads((ROOT/'results/R34.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R34 parity completion ledger mismatch')
    old=json.loads((ROOT/'results/R21.json').read_text(encoding='utf-8'))
    sat=json.loads((ROOT/'results/R33.json').read_text(encoding='utf-8'))
    rows=result['orders']
    if len(rows)!=9 or len(odd_rows)!=9:
        raise RuntimeError('R34 coverage length mismatch')
    for a,b,c,d in zip(rows,odd_rows,old['orders'],sat['orders'],strict=True):
        n=a['n']
        if n!=b['n'] or n!=c['n'] or n!=d['n'] or a['graphs']!=b['graphs'] or a['nonoverfull']!=b['nonoverfull'] or a['eligible']!=d['eligible']:
            raise RuntimeError('R34 atlas coverage mismatch')
        if a['legacy_one']!=c['direct_one_completions'] or a['legacy_two']!=c['direct_two_completions'] or a['legacy_odd_rows']!=c['direct_one_odd_cuts']+c['direct_odd_cuts']:
            raise RuntimeError('R34 legacy completion coverage mismatch')
        if a['saturated_graphs']!=(d['saturated'] if n%2==0 else 0):
            raise RuntimeError('R34 saturated coverage mismatch')
        if a['even_low_deficiency']!=a['odd_k']+a['even_k'] or a['even_low_deficiency']!=a['colorable_completions']+a['noncolorable_completions'] or a['cut_rows']!=a['even_low_deficiency']*(1<<(n+1)) or 2*a['mixed_rows']!=a['cut_rows'] or a['saturated_cut_rows']!=a['saturated_low_deficiency']*(1<<(n+1)) or 2*a['saturated_mixed_rows']!=a['saturated_cut_rows']:
            raise RuntimeError('R34 cut or coloring count mismatch')
    fixed=result['fixed']
    if fixed['legacy_two']!=old['controls']['direct_two_completions'] or fixed['legacy_odd_rows']!=old['controls']['direct_odd_cuts']:
        raise RuntimeError('R34 legacy fixed-palette coverage mismatch')
    if result['legacy_controls']['legacy_odd_rows']!=old['examples'][1]['direct_odd_cuts']+old['boundary']['direct_one_odd_cuts']:
        raise RuntimeError('R34 legacy example/boundary coverage mismatch')
    if len(result['controls'])!=4 or len(result['exceptions'])!=sum(a['noncolorable_completions'] for a in rows):
        raise RuntimeError('R34 control/exception coverage mismatch')
    total=lambda k:sum(a[k] for a in rows)
    print(f'[R34 PASS] {total("even_low_deficiency"):,} direct two-vertex completions ({total("odd_k"):,} newly eligible odd-palette cases); '
          f'{total("two_odd_components")} two-odd-component cases; {total("simple"):,} simple completions; '
          f'{total("cut_rows"):,} actual multigraph odd cuts; {total("saturated_low_deficiency"):,} saturated completions with {total("saturated_cut_rows"):,} additional odd cuts; '
          f'{total("legacy_odd_rows"):,} R21 atlas odd cuts independently replayed with multiplicity ({total("legacy_parallel_rows"):,} corrected counts); '
          f'{fixed["graphs"]} fixed-palette controls, four new targeted controls and {len(result["exceptions"])} recorded coloring-equivalence exception. Not Lean-certified.',flush=True)

def verify_port_orientation(odd_rows):
    result=port_orientation_run()
    expected=json.loads((ROOT/'results/R35.json').read_text(encoding='utf-8'))
    prior=json.loads((ROOT/'results/R34.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R35 exact port orientation ledger mismatch')
    rows=result['orders']
    if len(rows)!=9 or len(odd_rows)!=9:
        raise RuntimeError('R35 coverage length mismatch')
    for a,b,c in zip(rows,prior['orders'],odd_rows,strict=True):
        n=a['n']
        if n!=b['n'] or n!=c['n'] or a['graphs']!=b['graphs'] or a['graphs']!=c['graphs'] or a['nonoverfull']!=(b['nonoverfull'] if n%2==0 else 0) or a['eligible']!=(b['eligible'] if n%2==0 else 0) or a['applicable']!=b['even_low_deficiency'] or a['pair_cut_rows']!=b['mixed_rows']:
            raise RuntimeError('R35 atlas coverage differs from R34')
    for a in rows+[result['fixed']]:
        if a['split_profiles']!=a['orientation_queries'] or a['split_profiles']!=a['graph_valid']+a['graph_invalid'] or a['split_profiles']!=a['fixed_extend']+a['fixed_blocked'] or a['fixed_blocked']!=a['obstruction_cuts'] or a['explicit_extensions']!=a['fixed_extend']+a['repaired_by_recolor'] or a['graph_valid']!=a['explicit_extensions']+a['noncolorable_splits'] or a['universal_fixed']>a['universal_graph'] or a['simple_extensions']>a['simple_profiles']:
            raise RuntimeError('R35 incomplete orientation classification')
    fixed=result['fixed']
    if any(fixed[x]!=prior['fixed'][y] for x,y in [('graphs','graphs'),('nonoverfull','nonoverfull'),('eligible','eligible'),('applicable','even_low_deficiency'),('pair_cut_rows','mixed_rows')]):
        raise RuntimeError('R35 fixed-palette coverage mismatch')
    total=lambda k:sum(a[k] for a in rows)
    controls=result['controls']; boundary=result['boundary']
    if controls['targets']!=controls['feasible']+controls['infeasible'] or controls['profiles']!=sum(1 for m in product(range(3),repeat=6) if sum(m)<=7) or not controls['infeasible'] or not controls['feasible']:
        raise RuntimeError('R35 independent orientation controls missing')
    if boundary['valid']!=boundary['noncolorable'] or not boundary['valid'] or not boundary['independent_cubic_matchings'] or len(result['examples'])!=total('noncolorable_splits') or not total('independent_cubic_matchings'):
        raise RuntimeError('R35 noncolorable controls missing')
    if result['repair']['bad']!=prior['exceptions'][0]['completion'] or result['repair']['edges']!=prior['exceptions'][0]['edges']:
        raise RuntimeError('R35 R34 exception repair mismatch')
    print(f'[R35 PASS] {total("applicable"):,} applicable atlas graphs; {total("odd_at_most_two"):,} at most two odd deficiencies; '
          f'{total("split_profiles"):,} minimal-imbalance splits, {total("graph_valid"):,} cut-valid, {total("fixed_extend"):,} fixed-color extensions, '
          f'{total("repaired_by_recolor"):,} recoloring repairs and {total("noncolorable_splits")} outside-range negative splits; '
          f'{total("pair_cut_rows"):,} pair cut identities, {total("actual_odd_rows"):,} actual odd cuts, {total("path_reversals"):,} directed path reversals; '
          f'{controls["targets"]:,} independent orientation targets, {fixed["split_profiles"]} arbitrary fixed-palette splits; R34 exception repaired and Petersen boundary preserved. Not Lean-certified.',flush=True)

def verify_pair_compression(odd_rows):
    result=pair_compression_run()
    expected=json.loads((ROOT/'results/R36.json').read_text(encoding='utf-8'))
    prior=json.loads((ROOT/'results/R33.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R36 pair compression ledger mismatch')
    rows=result['orders']; sat=result['saturated']
    if len(rows)!=9 or len(sat)!=9 or len(odd_rows)!=9:
        raise RuntimeError('R36 coverage length mismatch')
    for a,b,c,d in zip(rows,sat,odd_rows,prior['orders'],strict=True):
        if a['n']!=b['n'] or a['n']!=c['n'] or a['n']!=d['n'] or a['graphs']!=c['graphs'] or a['nonoverfull']!=c['nonoverfull'] or a['eligible']!=d['eligible'] or b['graphs']!=d['saturated'] or b['nonoverfull']!=a['nonoverfull'] or b['eligible']!=a['eligible']:
            raise RuntimeError('R36 coverage differs from R11/R33')
        for x in (a,b):
            n=x['n']
            if x['pairs']!=x['nonoverfull']*n*(n-1)//2 or x['candidates']!=x['valid']+x['invalid'] or x['candidates']!=x['simple']+x['parallel'] or x['size_guarantee']!=x['global_guarantee']+x['improved'] or x['size_guarantee']>x['valid'] or x['valid']!=x['colored']+x['noncolorable'] or x['colored']!=x['lifts'] or x['tight']!=x['tight_glues'] or x['low_odd']!=x['low_glues'] or x['size_rows']!=x['candidates']*(n//2):
                raise RuntimeError('R36 incomplete pair classification')
            if n>=2 and (x['odd_rows']!=x['candidates']*(1<<(n-2)) or x['even_rows']!=x['candidates']*(1<<max(n-3,0))):
                raise RuntimeError('R36 subset coverage mismatch')
    p=result['profiles']
    if p['vectors']!=sum(5**i for i in range(1,7)) or not p['three'] or not p['four'] or not p['disjoint_checks'] or len(result['controls'])!=3 or result['boundary']['candidates']!=0 or result['boundary']['tight']!=0:
        raise RuntimeError('R36 profile or control coverage mismatch')
    total=lambda key:sum(x[key] for x in rows)
    st=lambda key:sum(x[key] for x in sat)
    print(f'[R36 PASS] {total("candidates"):,} atlas pair identifications, {total("valid"):,} non-overfull and {total("invalid"):,} obstructed; '
          f'{total("size_guarantee"):,} size guarantees ({total("improved"):,} beyond coarse deficiency); {total("odd_rows"):,} quotient odd rows, '
          f'{total("lifts"):,} explicit lifts; {total("tight_glues"):,} tight exterior glues; {st("candidates"):,} saturated pair identifications, '
          f'{st("lifts"):,} lifts, {st("tight_glues"):,} tight glues; {p["vectors"]:,} abstract critical deficiency vectors; three targeted controls and Petersen boundary. Not Lean-certified.',flush=True)

def verify_near_tight(odd_rows):
    result=near_tight_run()
    expected=json.loads((ROOT/'results/R37.json').read_text(encoding='utf-8'))
    prior=json.loads((ROOT/'results/R36.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R37 near-tight extension ledger mismatch')
    rows=result['orders'];sat=result['saturated']
    if len(rows)!=9 or len(sat)!=9 or len(odd_rows)!=9:
        raise RuntimeError('R37 coverage length mismatch')
    for a,b,c,d,e in zip(rows,sat,odd_rows,prior['orders'],prior['saturated'],strict=True):
        n=a['n'];odd=n%2
        if n!=b['n'] or n!=c['n'] or n!=d['n'] or n!=e['n'] or a['graphs']!=c['graphs'] or a['nonoverfull']!=odd*c['nonoverfull'] or a['nonoverfull']!=odd*d['nonoverfull'] or a['eligible']!=odd*d['eligible'] or b['graphs']!=odd*e['graphs'] or b['nonoverfull']!=a['nonoverfull'] or b['eligible']!=a['eligible'] or a['tight']!=odd*d['tight'] or b['tight']!=odd*e['tight']:
            raise RuntimeError('R37 coverage differs from R11/R36')
        if a['pairs']!=a['nonoverfull']*n*(n-1)//2 or b['pairs']!=a['pairs']:
            raise RuntimeError('R37 pair coverage mismatch')
    for a in rows+sat+result['boundary']+[x['metrics'] for x in result['controls']]:
        if a['tight']+a['near_one']+a['near_two']!=a['exterior_colorable']+a['exterior_noncolorable'] or a['exterior_colorable']!=a['balanced_colorings'] or a['balanced_colorings']!=a['exact_queries'] or a['exact_queries']!=a['brute_queries'] or a['exact_queries']!=a['fixed_success']+a['fixed_failure'] or a['fixed_failure']!=a['repaired']+a['unbalanced_repaired']+a['unresolved'] or a['lifts']!=a['fixed_success']+a['repaired']+a['unbalanced_repaired'] or not 0<=a['graph_guarantee_raw']<=a['graph_guarantee_matching']<=a['graph_guarantee_density']<=a['near_one'] or not 0<=a['no_perfect_matching']<=a['no_safe_matching']<=a['bad_supports']<=a['triple_supports'] or a['above_k_lifts']>a['loss_above_k'] or a['structural_guarantee']>a['structural_queries']:
            raise RuntimeError('R37 incomplete extension classification')
    if len(result['critical'])!=3 or len(result['boundary'])!=3 or len(result['controls'])!=5 or any(a['lifts'] or a['graph_guarantee_density'] or not a['unresolved'] for a in result['boundary']) or any(a['deletions']!=a['edges'] or a['incident_edges']!=a['intersection_checks'] for a in result['critical']):
        raise RuntimeError('R37 critical and targeted controls missing')
    p=result['parity'];q=result['abstract']
    if p['vectors']!=sum(sum((k-1)**r for r in range(1,4)) for k in range(2,9)) or not p['positive_slack_profiles'] or q['queries']!=q['feasible']+q['infeasible'] or not q['infeasible']:
        raise RuntimeError('R37 abstract controls incomplete')
    total=lambda key:sum(x[key] for x in rows)
    st=lambda key:sum(x[key] for x in sat)
    print(f'[R37 PASS] {total("exact_queries"):,} original and {st("exact_queries"):,} saturated exact fixed-color extensions; '
          f'{total("lifts"):,} and {st("lifts"):,} explicit lifts ({total("above_k_lifts"):,} and {st("above_k_lifts"):,} beyond pair compression); '
          f'{total("graph_guarantee_raw")} -> {total("graph_guarantee_density")} original and {st("graph_guarantee_raw")} -> {st("graph_guarantee_density")} saturated one-slack graph-only guarantees; '
          f'{total("repaired")+st("repaired"):,} balanced Kempe repairs and {total("unbalanced_repaired")+st("unbalanced_repaired")} unbalanced repairs; '
          f'{p["vectors"]} abstract critical deficiency vectors, {q["queries"]} independent list controls, five targeted controls and three noncolorable critical boundaries. Not Lean-certified.',flush=True)

def verify_exposed_matching(odd_rows):
    result=exposed_matching_run()
    expected=json.loads((ROOT/'results/R38.json').read_text(encoding='utf-8'))
    prior=json.loads((ROOT/'results/R37.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R38 exposed matching ledger mismatch')
    rows=result['orders'];sat=result['saturated']
    if len(rows)!=9 or len(sat)!=9 or len(odd_rows)!=9:raise RuntimeError('R38 coverage length')
    for a,b,c,d,e in zip(rows,sat,odd_rows,prior['orders'],prior['saturated'],strict=True):
        n=a['n'];odd=n%2
        if a['graphs']!=c['graphs'] or a['nonoverfull']!=odd*c['nonoverfull'] or a['nonoverfull']!=d['nonoverfull'] or a['eligible']!=d['eligible'] or b['graphs']!=e['graphs'] or b['nonoverfull']!=a['nonoverfull'] or b['eligible']!=a['eligible'] or b['tight']>b['nonoverfull'] or a['tight']>a['nonoverfull']:
            raise RuntimeError('R38 coverage differs from R11/R37')
    controls=[x['metrics'] for x in result['controls']];boundary=[x['metrics'] for x in result['boundary']]
    for a in rows+sat+controls+boundary:
        if a['face_matchings']!=a['safe_matchings']+a['unsafe_matchings'] or a['branches']!=a['safe_branches']+a['unsafe_only_branches'] or a['safe_branches']!=a['residual_colorings']+a['residual_noncolorable'] or a['lifts']!=a['residual_colorings'] or a['direct_density_rows']!=a['face_matchings']*(1<<max(a['n']-1,0)) or not 0<=a['cardinal_guarantees']<=a['cut_guarantees']<=a['all_safe_branches']<=a['safe_branches'] or not 0<=a['mean_guarantees']<=a['analytic_guarantees']<=a['stratified_guarantees']<=a['safe_branches'] or a['rowwise_guarantees']>a['safe_branches'] or a['cut_rows']!=a['cross_capacity_checks'] or a['cut_rows']!=a['analytic_lower_rows'] or a['alternative_lifts']+a['residual_noncolorable']!=a['first_residual_failures']:
            raise RuntimeError('R38 incomplete branch classification')
    if len(controls)!=63 or len(boundary)!=3 or any(a['lifts']!=a['branches'] for a in rows+sat+controls) or any(a['safe_branches'] or a['rowwise_guarantees'] or a['global_stratified_guarantees'] for a in boundary) or not sum(a['unsafe_matchings'] for a in controls) or not sum(a['rowwise_only'] for a in controls) or not sum(a['alternative_lifts'] for a in controls):
        raise RuntimeError('R38 positive or negative controls incomplete')
    total=lambda group,key:sum(a[key] for a in group)
    print(f'[R38 PASS] {total(rows,"tight")} original and {total(sat,"tight")} saturated tight graphs; {total(rows+sat,"branches"):,} exposed branches and verified lifts; '
          f'{total(rows+sat,"face_matchings"):,} atlas face matchings; 63 larger controls, {total(controls,"branches")} exposed branches, '
          f'{total(controls,"cardinal_guarantees")} cardinal -> {total(controls,"cut_guarantees")} cut guarantees; '
          f'{total(controls,"mean_guarantees")} coarse -> {total(controls,"analytic_guarantees")} analytic -> {total(controls,"rowwise_guarantees")} rowwise guarantees; '
          f'{total(controls,"unsafe_matchings")} unsafe matchings; {total(controls,"alternative_lifts")} alternate safe matching repairs; '
          f'{total(rows+sat+controls+boundary,"direct_density_rows"):,} direct odd rows; 3 critical boundaries. Not Lean-certified.',flush=True)

def verify_paired_matching(odd_rows):
    result=paired_matching_run()
    expected=json.loads((ROOT/'results/R39.json').read_text(encoding='utf-8'))
    prior=json.loads((ROOT/'results/R38.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R39 paired matching ledger mismatch')
    rows=result['orders'];sat=result['saturated']
    if len(rows)!=9 or len(sat)!=9 or len(odd_rows)!=9:raise RuntimeError('R39 coverage length')
    for a,b,c,d,e in zip(rows,sat,odd_rows,prior['orders'],prior['saturated'],strict=True):
        if a['n']!=c['n'] or a['graphs']!=c['graphs'] or a['graphs']!=d['graphs'] or b['graphs']!=e['graphs']:
            raise RuntimeError('R39 atlas coverage mismatch')
        for x,y in ((a,d),(b,e)):
            if x['tight']!=y['tight'] or x['eligible']!=y['tight_eligible'] or x['face']+x['palette_one']!=y['face_matchings'] or x['branches']+x['palette_one']!=y['branches']:
                raise RuntimeError('R39 tight face coverage differs from R38')
    controls=[x['metrics'] for x in result['controls']];boundary=[x['metrics'] for x in result['boundary']]
    for key in ('controls','boundary'):
        if [(x['n'],x['k'],x['edges']) for x in result[key]]!=[(x['n'],x['k'],x['edges']) for x in prior[key]]:raise RuntimeError('R39 control coverage differs from R38')
    for a in rows+sat+controls+boundary:
        if a['pairs']!=a['safe_pairs']+a['unsafe_pairs'] or a['unions']!=a['safe_unions']+a['unsafe_unions'] or a['unions']!=a['split_checks'] or a['unions']!=a['nonempty_paths']+a['same_exposure'] or a['direct_rows']!=a['unions']*(1<<max(a['n']-1,0)) or not 0<=a['cardinal_universal']<=a['cut_universal']<=a['branches_all_safe']<=a['branch_safe']<=a['pair_branches'] or a['branch_lifts']!=a['branch_safe'] or a['second_exposure_safe']>a['second_exposure_queries'] or a['both_safe_but_union_unsafe']>a['unsafe_pairs'] or a['cut_bound_checks']>a['cut_rows']:
            raise RuntimeError('R39 incomplete paired classification')
    if len(controls)!=63 or len(boundary)!=3 or any(a['branch_lifts']!=a['pair_branches'] for a in rows+sat+controls) or any(a['pairs'] or a['branch_safe'] or a['no_pair']!=a['pair_branches'] for a in boundary) or not sum(a['both_safe_but_union_unsafe'] for a in controls) or sum(a['first_safe_dead_end'] for a in controls)!=sum(a['repair_branches'] for a in controls) or not sum(a['repair_branches'] for a in controls):
        raise RuntimeError('R39 positive or negative controls incomplete')
    total=lambda group,key:sum(a[key] for a in group)
    allrows=rows+sat+controls+boundary
    print(f'[R39 PASS] {total(rows+sat,"pair_branches"):,} atlas and {total(controls,"pair_branches")} larger exposure-pair branches, all explicitly lifted; '
          f'{total(allrows,"pairs"):,} admissible disjoint matching pairs, {total(allrows,"unions"):,} distinct unions, {total(allrows,"direct_rows"):,} direct residual odd rows; '
          f'{total(allrows,"both_safe_but_union_unsafe"):,} individually safe but jointly unsafe pairs; {total(allrows,"second_exposure_queries"):,} second-exposure existence checks; '
          f'{total(allrows,"cardinal_universal"):,} -> {total(allrows,"cut_universal"):,} universal branch guarantees; {total(controls,"repair_branches")} larger dead-end branches repaired; three critical boundaries. Not Lean-certified.',flush=True)

def verify_batch_four():
    result=batch_four_run()
    expected=json.loads((ROOT/'results/R40.json').read_text(encoding='utf-8'))
    if result!=expected or result['graphs']!=1022 or result['disjoint_pairs']!=36594 or result['graph_lifts']!=6551:
        raise RuntimeError('R40 fourth-batch control ledger mismatch')
    print('[R40 PASS] '+json.dumps(result,sort_keys=True)+'; Lean certification requires full gate.',flush=True)

def verify_core_extensions():
    rows=core_extension_run()
    expected=json.loads((ROOT/'results/R41.json').read_text(encoding='utf-8'))
    catalog=json.loads((ROOT/'results/R29.json').read_text(encoding='utf-8'))['catalog']
    profiles=[(n,r['n'],i) for r in catalog for i,_ in enumerate(r['patterns']) for n in range(r['n'],12)]
    if rows!=expected or [(x['n'],x['core_order'],x['pattern']) for x in rows]!=profiles or len(rows)!=5:
        raise RuntimeError('R41 exhaustive extension coverage/ledger mismatch')
    for x in rows:
        if (x['all_extensions']!=x['independent_count'] or x['all_extensions']!=x['nonoverfull_extensions']+x['overfull_extensions'] or x['degree_maxima']!=x['independent_maxima'] or x['unique_states']!=x['positive_states']+x['overfull_states'] or x['noncolorable'] or x['restriction_checks']!=x['positive_states'] or x['odd_rows']!=(1<<(x['n']-1)) or x['independent_colorings']!=min(32,x['positive_states']) or not 0<x['nonoverfull_maxima']<=x['nonoverfull_extensions']):
            raise RuntimeError('R41 incomplete classification or maximal coverage')
    t=lambda key:sum(x[key] for x in rows)
    print(f'[R41 PASS] {t("all_extensions"):,} fixed-core degree-bounded labeled extensions; {t("nonoverfull_extensions"):,} non-overfull, all covered by explicit colorings; {t("degree_maxima"):,} independently enumerated degree-maximal roots; {t("nonoverfull_maxima"):,} independently checked non-overfull maxima; {t("positive_states"):,} positive orbit representatives; {t("density_branches"):,} exact density deletion branches; {t("independent_colorings")} independent matching-based color searches. Restricted coverage only, not Lean-certified.',flush=True)

def verify_low_cut(ext_rows):
    result=low_cut_run()
    expected=json.loads((ROOT/'results/R42.json').read_text(encoding='utf-8'))
    prior=json.loads((ROOT/'results/R27.json').read_text(encoding='utf-8'))
    controls=json.loads((ROOT/'results/R38.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R42 low-cut ledger mismatch')
    rows=result['orders'];positive=result['controls'];negative=result['boundary'];oracle=result['oracle']
    if len(rows)!=7 or len(ext_rows)!=9 or len(positive)!=63 or len(negative)!=3:raise RuntimeError('R42 incomplete coverage')
    for a,b,c in zip(rows,ext_rows[2:],prior['orders'],strict=True):
        if a['n']!=b['n'] or a['n']!=c['n'] or a['graphs']!=b['colorings'] or a['graphs']!=c['graphs'] or a['candidates']!=c['candidates'] or a['old_soft']!=c['new_soft']:
            raise RuntimeError('R42 coverage differs from R15/R27')
    for key,group in [('controls',positive),('boundary',negative)]:
        if [a['n'] for a in group]!=[a['n'] for a in controls[key]]:raise RuntimeError('R42 R38 control coverage')
    for a in rows+positive+negative:
        if (a['candidates']!=a['base_pruned']+a['local_pruned']+a['remaining'] or a['direct_rows']!=a['matching_checks']*(1<<(a['n']-1)) or not 0<=a['lifts']<=a['selected_safe']<=a['graphs'] or a['local_exact_checks']>a['candidates'] or a['cubic_checks']>a['matching_checks'] or a['low_cut_checks']>a['matching_checks']):
            raise RuntimeError('R42 incomplete budget or witness checks')
    if any(a['lifts']!=a['graphs'] or a['selected_safe']!=a['graphs'] or a['new_guarantee']!=a['graphs'] for a in rows+positive) or any(a['selected_safe'] or a['new_guarantee'] or a['lifts'] or not a['unsafe'] for a in negative) or sum(a['alternate_lifts'] for a in positive)!=1 or oracle['graphs']!=2247 or oracle['low_cut']!=2247 or oracle['disjoint_pairs']!=2 or oracle['quartic_controls']!=2 or oracle['quartic_overlap']<1:
        raise RuntimeError('R42 positive/negative or structural control failure')
    t=lambda group,key:sum(a[key] for a in group)
    allrows=rows+positive+negative
    print(f'[R42 PASS] {t(rows,"graphs"):,} atlas graphs; {t(rows,"candidates"):,} minimal-witness rows, {t(rows,"base_pruned"):,} base and {t(rows,"local_pruned"):,} local-budget exclusions; {t(rows,"old_soft"):,} -> {t(rows,"new_soft"):,} soft rows; {t(allrows,"matching_checks"):,} residual matchings, {t(allrows,"direct_rows"):,} direct odd rows; {t(allrows,"cubic_checks"):,} cubic bridge tests, {t(allrows,"low_cut_checks"):,} general cut tests; {t(allrows,"local_exact_checks"):,} independent local optima; {t(rows+positive,"lifts"):,} verified lifts, 63 larger and three negative controls; {oracle["graphs"]:,} labeled oracle cases. Not Lean-certified.',flush=True)

def verify_quartic_profiles():
    result=quartic_profile_run()
    expected=json.loads((ROOT/'results/R43.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R43 quartic profile ledger mismatch')
    rows=result['quartic'];g=result['general']
    if len(rows)!=15 or len({(r['n'],r['a'],r['b'],r['c'],r['t']) for r in rows})!=15:
        raise RuntimeError('R43 profile coverage')
    for r in rows:
        if (r['n']!=r['a']+r['b']+r['c'] or r['labeled_incidence']!=r['independent_incidence'] or r['labeled_graphs']!=r['independent_graphs'] or r['negative'] or not 0<=r['safe']==r['colorable']==r['nonoverfull']<=r['connected']<=r['val']<=r['graphs']):
            raise RuntimeError('R43 incomplete graph classification')
    if g['profiles']!=g['old_pass'] or g['old_pass']!=g['new_pass']+g['new_exclusions'] or g['critical_graphs']!=39 or g['new_exclusions']<=0:
        raise RuntimeError('R43 general profile coverage')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R43 PASS] {len(rows)} quartic critical profiles; {t("incidence")} incidence representatives; {t("graphs"):,} graph configurations and {t("labeled_graphs"):,} fixed-profile labeled graphs, independently counted; {t("colorable"):,} non-overfull connected configurations explicitly four-colored; {t("matching_checks"):,} independent matching checks; {g["new_exclusions"]:,} additional general-profile exclusions out of {g["old_pass"]:,} old-pass profiles; {g["independent_cap_checks"]:,} independent capacity checks. Degree-four computational coverage conditional on standard critical-graph lemmas; not Lean-certified.',flush=True)

def verify_quintic_profiles():
    result=quintic_profile_run()
    expected=json.loads((ROOT/'results/R44.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R44 exact ledger mismatch')
    small=result['small'];catalog=result['catalog'];real=result['realization'];general=result['general'];oracle=result['oracle']
    if len(small)!=20 or [r['n'] for r in catalog]!=list(range(9,15)) or [r['n'] for r in real]!=list(range(9,15)) or [r['k'] for r in general]!=list(range(2,9)):
        raise RuntimeError('R44 coverage')
    for r in small:
        if r['labeled']!=r['independent_labeled'] or r['ordered']!=r['independent_ordered'] or not 0<=r['colorings']==r['nonoverfull']<=r['connected']<=r['graphs']:
            raise RuntimeError('R44 incomplete small-order proof')
    for a,b in zip(catalog,real,strict=True):
        if (a['profiles']!=b['profiles'] or a['components']!=b['components'] or a['packing_excluded']!=b['packing_excluded'] or a['remaining']!=b['dp_excluded']+b['feasible'] or b['feasible']!=b['witnesses'] or b['profiles_feasible']>a['profiles']-a['profiles_excluded']):raise RuntimeError('R44 incidence realization ledger')
    for r in general:
        if r['charge_pass']!=sum(r[k] for k in ('packing_fail','distinct_fail','major_capacity_fail','total_capacity_fail','remaining')):raise RuntimeError('R44 general profile classification')
    if oracle['critical_graphs']!=39 or oracle['token_profiles']!=3003 or sum(r['colorings'] for r in small)!=9954 or sum(r['labeled'] for r in small)!=6831399:raise RuntimeError('R44 independent baseline mismatch')
    t=lambda rows,k:sum(r[k] for r in rows)
    print(f'[R44 PASS] {len(small)} degree-five profiles through order ten; {t(small,"graphs"):,} graph configurations, {t(small,"labeled"):,} fixed-profile labeled instances and {t(small,"colorings"):,} verified five-colorings; {t(catalog,"components")} low-component types through order fourteen, {t(real,"packing_excluded")} packing and {t(real,"dp_excluded")} exact incidence exclusions, {t(real,"witnesses")} structural realizations; {t(general,"charge_pass")-t(general,"remaining"):,} additional general-profile exclusions, {oracle["token_profiles"]:,} independent token packing optima. Partial degree-five coverage conditional on Vizing premises; not Lean-certified.',flush=True)

def verify_quintic_orbits():
    result=quintic_orbit_run()
    expected=json.loads((ROOT/'results/R45.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R45 exact ledger mismatch')
    rows=result['eleven'];general=result['general'];oracle=result['oracle']
    previous=json.loads((ROOT/'results/R44.json').read_text(encoding='utf-8'))
    from quintic_profile_checks import profiles
    omitted={(3,4,4,4),(4,4,4,4,4)}
    all_profiles={ds for ds,c,h in profiles(5,11)}
    if len(rows)!=15 or {tuple(r['low']) for r in rows}!=all_profiles-omitted:raise RuntimeError('R45 partial profile coverage')
    if sum(r['components'] for r in rows)>previous['catalog'][2]['components']:raise RuntimeError('R45 catalog counts')
    for r in rows:
        if r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable']+r['covered_overfull']+r['covered_disconnected']:raise RuntimeError('R45 orbit ledger')
    if sum(r['old'] for r in general)!=sum(r['remaining'] for r in previous['general']) or any(r['old']!=r['excluded']+r['remaining'] for r in general):raise RuntimeError('R45 general coverage')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R45 PASS] {len(rows)}/17 order-eleven quintic degree profiles; {t("graphs"):,} configurations, {t("labeled"):,} fixed-profile labeled instances, {t("colorings"):,} representative five-colorings; {sum(r["excluded"] for r in general):,} additional nested-budget exclusions, {oracle["selected_demand_vectors"]:,} independent demand tests. Partial order-eleven coverage; not Lean-certified.',flush=True)

def verify_quintic_completion():
    result=quintic_completion_run()
    expected=json.loads((ROOT/'results/R46.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R46 exact ledger mismatch')
    previous=json.loads((ROOT/'results/R45.json').read_text(encoding='utf-8'))
    catalog=json.loads((ROOT/'results/R44.json').read_text(encoding='utf-8'))
    from quintic_profile_checks import profiles
    rows=result['eleven'];allrows=previous['eleven']+rows
    required={ds for ds,c,h in profiles(5,11)}
    if len(rows)!=2 or len(allrows)!=len(required) or {tuple(r['low']) for r in allrows}!=required or sum(r['components'] for r in allrows)!=catalog['catalog'][2]['components']:
        raise RuntimeError('R46 incomplete order-eleven profile/component cover')
    for r in allrows:
        if r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable']+r['covered_overfull']+r['covered_disconnected']:
            raise RuntimeError('R46 orbit coverage mismatch')
    if any(r['graphs']!=r['covered_colorable'] or r['graph_orbits']!=r['colorings'] or r['negative_checks'] for r in rows):
        raise RuntimeError('R46 tight factorization coverage mismatch')
    g=result['general'];old=[r for r in previous['general'] if r['k']<=7]
    if [r['k'] for r in g]!=list(range(3,8)) or [r['k'] for r in g]!=[r['k'] for r in old] or any(a['old']!=b['remaining'] or a['old']!=a['remaining']+a['excluded'] for a,b in zip(g,old,strict=True)):
        raise RuntimeError('R46 general profile cover mismatch')
    h=result['hall_oracle'];f=result['factor_oracle']
    if h['profiles']!=h['feasible']+h['infeasible'] or h['profiles']!=44858 or h['subset_rows']!=1887048 or f['graphs']!=289 or f['noncolorable']!=13 or f['colorable']!=276:
        raise RuntimeError('R46 independent oracle coverage')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R46 PASS] 17/17 order-eleven quintic profiles (R45+R46); {t("graphs"):,} new configurations, {t("labeled"):,} fixed-component labeled instances, {t("colorings"):,} verified five-colorings; {sum(r["excluded"] for r in g):,} additional general Hall exclusions; {h["profiles"]:,} independent demand vectors and {h["subset_rows"]:,} direct subset rows; {f["graphs"]} independent tight-factorization controls. Complete degree-five computational coverage through order eleven conditional on Vizing premises; not Lean-certified.',flush=True)

def verify_full_incidence():
    result=full_incidence_run()
    expected=json.loads((ROOT/'results/R47.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R47 exact ledger mismatch')
    from full_incidence_checks import TARGETS
    from quintic_profile_checks import profiles,low_catalog
    rows=result['twelve'];required={ds for ds,c,h in profiles(5,12)}
    if len(required)!=21 or len(rows)!=13 or {tuple(r['low']) for r in rows}!=TARGETS or not TARGETS<=required:
        raise RuntimeError('R47 partial profile coverage mismatch')
    for r in rows:
        if (r['components']!=len(list(low_catalog(tuple(r['low']),12))) or r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['graph_orbits']!=r['colorings'] or r['covered_overfull'] or r['covered_disconnected']):
            raise RuntimeError('R47 incomplete orbit coverage')
    old=json.loads((ROOT/'results/R46.json').read_text(encoding='utf-8'))['general'];g=result['general']
    if [r['k'] for r in g]!=list(range(3,8)) or any(a['k']!=b['k'] or a['old']!=b['old'] or a['hall_pass']!=b['remaining'] or a['hall_pass']!=a['remaining']+a['excluded'] for a,b in zip(g,old,strict=True)):
        raise RuntimeError('R47 general coverage mismatch')
    o=result['oracle']
    if o['profiles']!=o['feasible']+o['infeasible'] or o['profiles']!=85105 or o['matrices']!=68731:
        raise RuntimeError('R47 independent oracle coverage mismatch')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R47 PASS] 13/21 order-twelve quintic profiles; {t("graphs"):,} configurations, {t("labeled"):,} fixed-component labeled instances, {t("colorings"):,} verified five-colorings; {sum(r["excluded"] for r in g):,} additional full-incidence exclusions, {sum(r["histograms"] for r in g):,} histograms, {o["profiles"]:,} independent demand tests. Partial order-twelve coverage; not Lean-certified.',flush=True)

def verify_batch_five():
    result=batch_five_run()
    expected=json.loads((ROOT/'results/R48.json').read_text(encoding='utf-8'))
    if result!=expected:
        raise RuntimeError('R48 fifth-batch exact ledger mismatch')
    if (result['graphs']!=1099 or result['prescribed_exposures']!=664 or
        result['unique_exposures']!=result['matching_candidates'] or
        result['hall_lower_rows']!=result['hall_upper_rows'] or
        result['hall_lower_rows']!=result['hall_deficit_rows'] or
        result['branch_edges']!=result['cover_deletions']):
        raise RuntimeError('R48 fifth-batch independent coverage mismatch')
    print('[R48 PASS] '+json.dumps(result,sort_keys=True)+'; Lean certification requires full gate.',flush=True)

def verify_low_realization():
    result=low_realization_run()
    expected=json.loads((ROOT/'results/R51.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R51 exact ledger mismatch')
    from low_realization_checks import NEW_TARGETS
    from full_incidence_checks import TARGETS
    from quintic_profile_checks import profiles,low_catalog
    old=json.loads((ROOT/'results/R47.json').read_text(encoding='utf-8'))
    rows=result['twelve'];required={ds for ds,c,h in profiles(5,12)}
    if {tuple(r['low']) for r in rows}!=NEW_TARGETS or NEW_TARGETS & TARGETS or not NEW_TARGETS<=required or len(NEW_TARGETS|TARGETS)!=14:
        raise RuntimeError('R51 partial cover mismatch')
    for r in rows:
        if (r['components']!=len(list(low_catalog(tuple(r['low']),12))) or r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['graph_orbits']!=r['colorings'] or r['covered_overfull'] or r['covered_disconnected']):
            raise RuntimeError('R51 orbit coverage mismatch')
    g=result['general'];prev=[r for r in old['general'] if r['k']<=6]
    if [r['k'] for r in g]!=list(range(3,7)) or any(a['k']!=b['k'] or a['old']!=b['remaining'] or a['old']!=a['remaining']+a['excluded'] for a,b in zip(g,prev,strict=True)):
        raise RuntimeError('R51 joint coverage mismatch')
    q=result['quintic_oracle'];l=result['low_oracle']
    catalog=json.loads((ROOT/'results/R44.json').read_text(encoding='utf-8'))['realization']
    if q['profiles']!=sum(r['profiles'] for r in catalog) or q['components']!=sum(r['components'] for r in catalog) or q['feasible']!=sum(r['profiles_feasible'] for r in catalog) or q['profiles']!=q['feasible']+q['infeasible']:
        raise RuntimeError('R51 independent quintic catalog mismatch')
    if l['sequences']!=l['feasible']+l['infeasible'] or l['witnesses']!=l['feasible']:
        raise RuntimeError('R51 independent low-graph oracle mismatch')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R51 PASS] 14/21 cumulative order-twelve quintic profiles; {t("graphs"):,} new configurations, {t("labeled"):,} fixed-component labeled instances, {t("colorings"):,} verified representative five-colorings; {sum(r["excluded"] for r in g):,} additional joint-realization exclusions; {l["sequences"]:,} independent low-degree sequences, {q["profiles"]} quintic profiles. No new Lean promotion.',flush=True)

def verify_balanced_factor():
    result=balanced_factor_run()
    expected=json.loads((ROOT/'results/R52.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R52 exact ledger mismatch')
    from quintic_profile_checks import profiles,low_catalog
    from full_incidence_checks import TARGETS
    from low_realization_checks import NEW_TARGETS as R51_TARGETS
    from balanced_factor_checks import NEW_TARGETS as R52_TARGETS
    required={ds for ds,c,h in profiles(5,12)}
    rows=result['twelve'];old=TARGETS|R51_TARGETS
    if len(required)!=21 or len(old)!=14 or {tuple(r['low']) for r in rows}!=R52_TARGETS or R52_TARGETS&old or not R52_TARGETS<=required or len(old|R52_TARGETS)!=15:
        raise RuntimeError('R52 partial order-twelve coverage mismatch')
    for r in rows:
        if r['components']!=len(list(low_catalog(tuple(r['low']),12))) or r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['colorings']!=r['graph_orbits'] or r['covered_overfull'] or r['covered_disconnected']:
            raise RuntimeError('R52 orbit coverage mismatch')
    o=result['exposure'];p=result['pairs']
    if (o['graphs']!=o['colors']+o['noncolorable'] or o['option_checks']!=o['graphs']+o['boundary_critical'] or o['cover_checks']!=o['option_checks'] or o['critical_option_checks']!=o['critical_deletions']+o['ordinary_deletions'] or o['critical_cover_checks']!=o['critical_option_checks'] or o['critical_deletions']!=o['critical_relaxed'] or o['critical_deletions']!=o['critical_endpoint_disjoint'] or o['boundary_critical']!=3 or o['boundary_relaxation_accepts']!=3 or p['subset_pass']!=p['feasible']+p['subset_false_positive'] or p['combined_pass']!=p['feasible']+p['combined_false_positive']):
        raise RuntimeError('R52 independent coverage mismatch')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R52 PASS] 15/21 cumulative order-twelve quintic profiles; {t("graphs"):,} new configurations, {t("labeled"):,} fixed-profile labeled instances, {t("colorings"):,} verified five-colorings; {o["graphs"]:,} exact balanced-factorization controls, {o["critical_deletions"]:,} critical deletion controls, {p["instances"]:,} independent pair-clone controls. No new Lean promotion.',flush=True)

def verify_linked_exposure():
    result=linked_exposure_run()
    expected=json.loads((ROOT/'results/R53.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R53 exact ledger mismatch')
    from quintic_profile_checks import profiles,low_catalog
    from full_incidence_checks import TARGETS
    from low_realization_checks import NEW_TARGETS as R51
    from balanced_factor_checks import NEW_TARGETS as R52
    from linked_exposure_checks import NEW_TARGETS as R53
    required={ds for ds,c,h in profiles(5,12)};old=TARGETS|R51|R52
    rows=result['twelve']
    if len(required)!=21 or len(old)!=15 or R53&old or not R53<=required or {tuple(r['low']) for r in rows}!=R53 or len(old|R53)!=16:
        raise RuntimeError('R53 incomplete profile cover')
    for r in rows:
        if r['components']!=len(list(low_catalog(tuple(r['low']),12))) or r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['colorings']!=r['graph_orbits'] or r['covered_overfull'] or r['covered_disconnected']:
            raise RuntimeError('R53 orbit count mismatch')
    o=result['linked'];prev=json.loads((ROOT/'results/R52.json').read_text(encoding='utf-8'))['exposure']
    if (o['ordinary']!=prev['ordinary_deletions'] or o['critical']!=prev['critical_deletions'] or o['boundary']!=prev['boundary_critical'] or o['independent_groups']!=o['ordinary']+o['critical'] or o['independent_covers']!=2*o['independent_groups'] or o['relaxed']!=o['critical']+o['ordinary']-prev['endpoint_relaxation_rejects'] or o['relaxed']!=o['pairwise']+o['pair_exclusions'] or o['pairwise']!=o['linked']+o['link_exclusions'] or o['actual_linked_paths']<o['critical'] or o['boundary_pair_relaxed']!=42):
        raise RuntimeError('R53 independent criticality coverage mismatch')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R53 PASS] 16/21 cumulative order-twelve quintic profiles; {t("graphs"):,} new configurations, {t("labeled"):,} fixed-profile labeled instances, {t("colorings"):,} representative five-colorings; {o["link_exclusions"]:,} additional critical-deletion relaxation exclusions; {o["critical"]} critical deletions, {o["actual_linked_paths"]} verified actual Kempe paths, {o["independent_pairs"]:,} pair rows. No new Lean promotion.',flush=True)

def verify_simultaneous_exposure():
    result=simultaneous_exposure_run()
    expected=json.loads((ROOT/'results/R54.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R54 exact ledger mismatch')
    from quintic_profile_checks import profiles,low_catalog
    from full_incidence_checks import TARGETS
    from low_realization_checks import NEW_TARGETS as R51
    from balanced_factor_checks import NEW_TARGETS as R52
    from linked_exposure_checks import NEW_TARGETS as R53
    from simultaneous_exposure_checks import NEW_TARGETS as R54
    required={ds for ds,c,h in profiles(5,12)};old=TARGETS|R51|R52|R53;rows=result['twelve']
    if len(required)!=21 or len(old)!=16 or R54&old or not R54<=required or {tuple(r['low']) for r in rows}!=R54 or len(old|R54)!=17:
        raise RuntimeError('R54 incomplete profile cover')
    for r in rows:
        if r['components']!=len(list(low_catalog(tuple(r['low']),12))) or r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['colorings']!=r['graph_orbits'] or r['covered_overfull'] or r['covered_disconnected']:
            raise RuntimeError('R54 orbit count mismatch')
    o=result['simultaneous'];x=result['extended'];prev=json.loads((ROOT/'results/R53.json').read_text(encoding='utf-8'))['linked']
    if o['ordinary']!=prev['ordinary'] or o['critical']!=prev['critical'] or o['boundary']!=prev['boundary'] or o['pair_pass']!=prev['linked']:
        raise RuntimeError('R54 baseline query coverage mismatch')
    for g in (o,x):
        if g['critical_preserved']!=g['critical'] or g['independent_partitions']!=g['ordinary']+g['critical'] or g['cut_rows']!=g['independent_cut_rows'] or g['cut_rows']>g['parity_rows']:
            raise RuntimeError('R54 independent control mismatch')
        for key in ('pair','parity','cut','simultaneous'):
            if g[key+'_pass']!=g['ordinary_'+key]+g['critical']:
                raise RuntimeError('R54 critical preservation mismatch')
        if not g['pair_pass']>=g['parity_pass']>=g['cut_pass']>=g['simultaneous_pass']:
            raise RuntimeError('R54 nested relaxation mismatch')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R54 PASS] 17/21 cumulative order-twelve quintic profiles; {t("graphs"):,} new configurations, {t("labeled"):,} fixed-component labeled instances, {t("colorings"):,} representative five-colorings; {o["pair_pass"]-o["simultaneous_pass"]:,} additional baseline critical-deletion exclusions, {x["pair_pass"]-x["simultaneous_pass"]:,} extended-control exclusions; {o["critical"]+x["critical"]:,} critical deletions preserved; {o["independent_cut_rows"]+x["independent_cut_rows"]:,} independent cut rows. No new Lean promotion.',flush=True)

def verify_kempe_closure():
    result=kempe_closure_run()
    expected=json.loads((ROOT/'results/R55.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R55 exact ledger mismatch')
    from quintic_profile_checks import profiles,low_catalog
    from full_incidence_checks import TARGETS
    from low_realization_checks import NEW_TARGETS as R51
    from balanced_factor_checks import NEW_TARGETS as R52
    from linked_exposure_checks import NEW_TARGETS as R53
    from simultaneous_exposure_checks import NEW_TARGETS as R54
    from kempe_closure_checks import NEW_TARGETS as R55
    required={ds for ds,c,h in profiles(5,12)};old=TARGETS|R51|R52|R53|R54;rows=result['twelve']
    if len(required)!=21 or len(old)!=17 or R55&old or not R55<=required or {tuple(r['low']) for r in rows}!=R55 or len(old|R55)!=18:
        raise RuntimeError('R55 incomplete profile cover')
    for r in rows:
        if r['components']!=len(list(low_catalog(tuple(r['low']),12))) or r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['colorings']!=r['graph_orbits'] or r['covered_overfull'] or r['covered_disconnected']:
            raise RuntimeError('R55 orbit count mismatch')
    previous=json.loads((ROOT/'results/R54.json').read_text(encoding='utf-8'))
    o=result['closure'];x=result['extended']
    for g,prev in ((o,previous['simultaneous']),(x,previous['extended'])):
        if any(g[key]!=prev[key] for key in ('ordinary','critical','boundary')) or g['ordinary_linked']!=prev['ordinary_simultaneous'] or g['critical_linked']!=prev['critical_preserved']:
            raise RuntimeError('R55 baseline coverage mismatch')
        if g['ordinary_linked']!=g['ordinary_extended']+g['ordinary_closed']+g['ordinary_truncated'] or g['critical_linked']!=g['critical_closed']+g['critical_truncated'] or g['critical_linked']!=g['critical'] or g['states']!=g['oracle_rows']+g['ordinary_extended'] or sum(g['depth_hist'].values())!=g['ordinary_extended']:
            raise RuntimeError('R55 closure coverage mismatch')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R55 PASS] 18/21 cumulative order-twelve quintic profiles; {t("graphs"):,} new configurations, {t("labeled"):,} fixed-component labeled instances, {t("colorings"):,} representative five-colorings; {o["ordinary_extended"]+x["ordinary_extended"]:,} additional ordinary deletion exclusions by verified Kempe recoloring; {o["critical"]+x["critical"]} critical deletions preserved; {o["oracle_rows"]+x["oracle_rows"]:,} independent swap neighborhoods. No new Lean promotion.',flush=True)

def verify_star_rematch():
    result=star_rematch_run()
    expected=json.loads((ROOT/'results/R56.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R56 exact ledger mismatch')
    from quintic_profile_checks import profiles,low_catalog
    from full_incidence_checks import TARGETS
    from low_realization_checks import NEW_TARGETS as R51
    from balanced_factor_checks import NEW_TARGETS as R52
    from linked_exposure_checks import NEW_TARGETS as R53
    from simultaneous_exposure_checks import NEW_TARGETS as R54
    from kempe_closure_checks import NEW_TARGETS as R55
    from star_rematch_checks import NEW_TARGETS as R56
    required={ds for ds,c,h in profiles(5,12)};old=TARGETS|R51|R52|R53|R54|R55;rows=result['twelve']
    if len(required)!=21 or len(old)!=18 or R56&old or not R56<=required or {tuple(r['low']) for r in rows}!=R56 or len(old|R56)!=19:
        raise RuntimeError('R56 incomplete profile cover')
    for r in rows:
        if r['components']!=len(list(low_catalog(tuple(r['low']),12))) or r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['colorings']!=r['graph_orbits'] or r['covered_overfull'] or r['covered_disconnected']:
            raise RuntimeError('R56 orbit count mismatch')
    prev=json.loads((ROOT/'results/R55.json').read_text(encoding='utf-8'))
    o=result['star'];x=result['extended'];a=result['abstract']
    for g,p in ((o,prev['closure']),(x,prev['extended'])):
        if any(g[key]!=p[key] for key in ('ordinary','critical','boundary','ordinary_linked','critical_linked')) or g['critical_preserved']!=g['critical']:
            raise RuntimeError('R56 baseline coverage mismatch')
        if g['ordinary_recovered']+g['ordinary_remaining']!=g['ordinary_linked'] or g['star_queries']!=2*(g['ordinary_linked']+g['critical_linked']) or g['star_queries']!=g['direct_lifts']+g['obstructions'] or g['swap_lifts']>g['exterior_swaps']:
            raise RuntimeError('R56 star coverage mismatch')
    if a['instances']!=a['extendable']+a['obstructions'] or not a['hole_rows'] or not a['hall_subsets']:
        raise RuntimeError('R56 abstract control coverage mismatch')
    t=lambda key:sum(r[key] for r in rows)
    print(f'[R56 PASS] 19/21 cumulative order-twelve quintic profiles; {t("graphs"):,} new configurations, {t("labeled"):,} fixed-component labeled instances, {t("colorings"):,} representative five-colorings; {o["ordinary_recovered"]+x["ordinary_recovered"]:,} ordinary deletion recoveries by star rematching, {o["critical_preserved"]+x["critical_preserved"]:,} critical deletions preserved; {a["instances"]:,} abstract Hall controls. No new Lean promotion.',flush=True)

def verify_batch_six():
    result=batch_six_run()
    expected=json.loads((ROOT/'results/R57.json').read_text(encoding='utf-8'))
    if result!=expected['checks']:
        raise RuntimeError('R57 sixth-batch exact ledger mismatch')
    from quintic_profile_checks import profiles
    required={ds for ds,c,h in profiles(5,12)}
    rows=[r for rev in (47,51,52,53,54,55,56) for r in json.loads((ROOT/f'results/R{rev}.json').read_text(encoding='utf-8'))['twelve']]
    covered={tuple(r['low']) for r in rows}
    if len(rows)!=len(covered) or not covered<=required or len(required)!=21 or len(covered)!=19:
        raise RuntimeError('R57 cumulative quintic profile cover mismatch')
    for r in rows:
        if r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['colorings']!=r['graph_orbits'] or r['covered_overfull'] or r['covered_disconnected']:
            raise RuntimeError('R57 cumulative quintic classification mismatch')
    cover={'required':len(required),'covered':len(covered),'remaining':[list(x) for x in sorted(required-covered)],**{key:sum(r[key] for r in rows) for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')}}
    if cover!=expected['profile_cover']:
        raise RuntimeError('R57 cumulative quintic total mismatch')
    if (result['graphs']!=1099 or result['component_swaps']!=result['component_boundary'] or result['least_obstructions']!=result['hole_sets'] or result['submodular_rows']!=result['deficient_intersections'] or result['linked_palette']!=result['simultaneous_cut'] or result['fixed_star_hall']!=2*result['deletion_colorings']):
        raise RuntimeError('R57 independent coverage mismatch')
    print(f'[R57 PASS] {cover["covered"]}/{cover["required"]} cumulative order-twelve quintic profiles, {cover["graphs"]:,} configurations, {cover["colorings"]:,} representative five-colorings; {result["component_swaps"]:,} component swaps, {result["star_injection_rows"]:,} star-injection comparisons, {result["least_obstructions"]:,} least Hall obstructions. Lean certification requires full gate.',flush=True)

def verify_paired_hall():
    result=paired_hall_run()
    expected=json.loads((ROOT/'results/R58.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R58 exact ledger mismatch')
    from paired_hall_checks import TARGET,SELECTED
    from quintic_profile_checks import profiles,incidence
    from quintic_orbit_checks import perms,image
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    previous=json.loads((ROOT/'results/R57.json').read_text(encoding='utf-8'))['profile_cover']
    if previous['covered']!=19 or previous['required']!=21 or list(TARGET) not in previous['remaining'] or len(result['partial'])!=1:
        raise RuntimeError('R58 incomplete-profile baseline mismatch')
    row=result['partial'][0];all_masks=set(incidence(TARGET,9,TARGET))
    selected={tuple(sorted(image(x,p) for x in m)) for m in SELECTED for p in perms(TARGET)}
    count=lambda m:degree_count(tuple(sorted(5-x.bit_count() for x in m)))
    if tuple(row['low'])!=TARGET or row['selected']!=[list(m) for m in SELECTED] or not selected<all_masks or row['incidence_orbits']!=len(SELECTED) or row['incidences']!=len(selected) or row['total_incidences']!=len(all_masks) or row['total_graphs']!=sum(map(count,all_masks)) or row['graphs']!=sum(map(count,selected)) or row['labeled']!=sum(multiplicity(m)*count(m) for m in selected) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable'] or row['colorings']!=row['graph_orbits'] or row['covered_overfull'] or row['covered_disconnected']:
        raise RuntimeError('R58 partial incidence coverage mismatch')
    old=json.loads((ROOT/'results/R56.json').read_text(encoding='utf-8'))
    for g,p in ((result['paired'],old['star']),(result['extended'],old['extended'])):
        if any(g[key]!=p[key] for key in ('ordinary','critical','boundary','ordinary_linked','critical_linked')) or g['stars']!=p['star_queries'] or g['direct']!=p['direct_lifts'] or g['obstructions']!=p['obstructions'] or g['critical_preserved']!=g['critical'] or g['stars']!=g['direct']+g['obstructions'] or g['obstructions']!=g['escape_stars']+g['closed_stars'] or g['path_rows']!=g['paired_paths']+g['escape_lifts'] or g['ordinary_recovered']>p['ordinary_recovered'] or g['odd_sets']<g['three_rows']:
            raise RuntimeError('R58 paired Hall coverage mismatch')
    t=lambda key:sum(result[g][key] for g in ('paired','extended'))
    print(f'[R58 PASS] 19/21 complete quintic order-twelve profiles, plus {row["graphs"]:,}/{row["total_graphs"]:,} configurations of (3,3,3); {row["colorings"]:,} additional representative colorings; {t("path_rows"):,} independent alternating path checks, {t("escape_lifts"):,} explicit escape lifts, {t("critical_preserved")} critical deletions preserved; {t("odd_sets"):,} strengthened odd Hall cuts. No new Lean promotion.',flush=True)

def verify_hall_tree():
    result=hall_tree_run()
    expected=json.loads((ROOT/'results/R59.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R59 exact ledger mismatch')
    from hall_tree_checks import TARGET,SELECTED
    from paired_hall_checks import SELECTED as PREVIOUS
    from quintic_profile_checks import incidence
    from quintic_orbit_checks import perms,image
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    prior=json.loads((ROOT/'results/R58.json').read_text(encoding='utf-8'))
    p=prior['partial'][0];rows=result['partial']
    if len(rows)!=1:raise RuntimeError('R59 profile row coverage')
    r=rows[0];all_masks=set(incidence(TARGET,9,TARGET))
    expand=lambda seeds:{tuple(sorted(image(x,q) for x in m)) for m in seeds for q in perms(TARGET)}
    old,new=expand(PREVIOUS),expand(SELECTED)
    count=lambda m:degree_count(tuple(sorted(5-x.bit_count() for x in m)))
    if old&new or not old|new<all_masks or r['selected']!=[list(m) for m in SELECTED] or tuple(r['low'])!=TARGET or r['incidence_orbits']!=len(SELECTED) or r['incidences']!=len(new) or r['total_incidences']!=len(all_masks) or r['total_graphs']!=sum(map(count,all_masks)) or r['graphs']!=sum(map(count,new)) or p['graphs']!=sum(map(count,old)) or r['labeled']!=sum(multiplicity(m)*count(m) for m in new) or r['ordered']!=r['independent_ordered'] or r['labeled']!=r['independent_labeled'] or r['graphs']!=r['covered_colorable'] or r['colorings']!=r['graph_orbits'] or r['covered_overfull'] or r['covered_disconnected']:
        raise RuntimeError('R59 disjoint partial orbit coverage mismatch')
    a=result['actual'];g=result['graph'];b=result['abstract']
    t=lambda key:sum(prior[x][key] for x in ('paired','extended'))
    if a['stars']!=t('stars') or a['closed']!=t('closed_stars') or a['outer_colors']!=t('cut_colors') or a['critical']!=t('critical_preserved') or a['critical_closed']!=2*a['critical'] or a['even']+a['odd']!=a['closed'] or not a['both_tight']<=a['outer_tight']<=a['even'] or a['tree']>a['closed'] or g['critical_preserved']!=g['critical'] or g['val_graphs']!=g['critical']+g['ordinary']+g['noncritical_class2'] or not g['critical']<=g['tree_graphs']<=g['budget_graphs']<=g['paired_graphs']<=g['val_graphs'] or not g['tree_orientations']<=g['budget_orientations']<=g['paired_orientations']<=g['orientations'] or b['quota_cases']!=b['quota_positive']+b['quota_negative'] or b['targeted_graphs']!=1 or not b['targeted_matching_checks']:
        raise RuntimeError('R59 Hall tree coverage mismatch')
    print(f'[R59 PASS] 19/21 complete quintic order-twelve profiles; {p["graphs"]+r["graphs"]:,}/{r["total_graphs"]:,} configurations of (3,3,3), {r["colorings"]:,} new representative colorings; {g["paired_graphs"]-g["budget_graphs"]} additional graph-only exclusions, {a["critical"]} critical deletion controls preserved, {a["tree"]:,} minimum-mass trees, {b["trees"]:,} independent Prufer tree counts. No new Lean promotion.',flush=True)

def verify_hall_cut():
    result=hall_cut_run()
    expected=json.loads((ROOT/'results/R60.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R60 exact ledger mismatch')
    from hall_cut_checks import TARGET,SELECTED
    from paired_hall_checks import SELECTED as R58
    from hall_tree_checks import SELECTED as R59
    from quintic_profile_checks import incidence
    from quintic_orbit_checks import perms,image
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    all_masks=set(incidence(TARGET,9,TARGET))
    expand=lambda seeds:{tuple(sorted(image(x,q) for x in m)) for m in seeds for q in perms(TARGET)}
    count=lambda m:degree_count(tuple(sorted(5-x.bit_count() for x in m)))
    prior=[json.loads((ROOT/f'results/R{rev}.json').read_text(encoding='utf-8'))['partial'][0] for rev in (58,59)]
    if len(result['partial'])!=1:raise RuntimeError('R60 partial profile row count')
    r=result['partial'][0];seen=set();total=0
    for row,seeds in zip(prior+[r],(R58,R59,SELECTED)):
        new=expand(seeds)
        if seen&new or not new<=all_masks or tuple(row['low'])!=TARGET or row['selected']!=[list(m) for m in seeds] or row['incidence_orbits']!=len(seeds) or row['incidences']!=len(new) or row['total_incidences']!=len(all_masks) or row['total_graphs']!=sum(map(count,all_masks)) or row['graphs']!=sum(map(count,new)) or row['labeled']!=sum(multiplicity(m)*count(m) for m in new) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable'] or row['colorings']!=row['graph_orbits'] or row['covered_overfull'] or row['covered_disconnected']:
            raise RuntimeError('R60 disjoint orbit coverage mismatch')
        seen|=new;total+=row['graphs']
    if not seen<all_masks or total!=sum(map(count,seen)):raise RuntimeError('R60 cumulative orbit coverage mismatch')
    p=json.loads((ROOT/'results/R59.json').read_text(encoding='utf-8'));g=result['graph'];a=result['actual'];t=result['targeted']
    if any(g[key]!=p['graph'][key] for key in ('graphs','val_graphs','critical','ordinary','noncritical_class2','orientations','critical_preserved','boundary')) or g['old_graphs']!=p['graph']['tree_graphs'] or g['old_orientations']!=p['graph']['tree_orientations'] or not g['critical']<=g['new_graphs']<=g['old_graphs'] or g['new_orientations']>g['old_orientations'] or g['trees_tested']!=sum(g.get('tree_result_'+str(i),0) for i in range(4)) or g['cut_survivors']!=g['tree_result_3'] or g['domain_survivors']-g['edge_survivors']!=g.get('tree_result_1',0) or g['edge_survivors']-g['cut_survivors']!=g.get('tree_result_2',0):
        raise RuntimeError('R60 graph screen coverage mismatch')
    if any(a[key]!=p['actual'][key] for key in p['actual']) or a['actual_tree_verified']!=a['tree'] or a['cut_survivors']!=a['tree'] or a['matching_domains']!=a['tree_rows'] or t['target']['tree_result_1']!=1 or t['abstract']['cases']!=31*31*9 or not t['abstract']['interval_gap']:
        raise RuntimeError('R60 actual or targeted coverage mismatch')
    print(f'[R60 PASS] 19/21 complete quintic order-twelve profiles; {total:,}/{r["total_graphs"]:,} configurations of (3,3,3), {r["colorings"]:,} new representative colorings; {g["trees_tested"]:,} graph-only Hall trees, {g["cut_rows"]+a["cut_rows"]:,} cut count comparisons, {a["actual_tree_verified"]:,} actual tree witnesses, {a["critical"]} critical deletions preserved. No new Lean promotion.',flush=True)

def verify_hall_partition():
    result=hall_partition_run()
    expected=json.loads((ROOT/'results/R61.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R61 exact ledger mismatch')
    from hall_partition_checks import TARGET,SELECTED
    from hall_cut_checks import SELECTED as R60
    from paired_hall_checks import SELECTED as R58
    from hall_tree_checks import SELECTED as R59
    from quintic_profile_checks import incidence
    from quintic_orbit_checks import perms,image
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    all_masks=set(incidence(TARGET,9,TARGET))
    expand=lambda seeds:{tuple(sorted(image(x,q) for x in m)) for m in seeds for q in perms(TARGET)}
    count=lambda m:degree_count(tuple(sorted(5-x.bit_count() for x in m)))
    prior=[json.loads((ROOT/f'results/R{rev}.json').read_text(encoding='utf-8'))['partial'][0] for rev in (58,59,60)]
    if len(result['partial'])!=1:raise RuntimeError('R61 partial profile row count')
    r=result['partial'][0];seen=set();total=0
    for row,seeds in zip(prior+[r],(R58,R59,R60,SELECTED)):
        new=expand(seeds)
        if seen&new or not new<=all_masks or tuple(row['low'])!=TARGET or row['selected']!=[list(m) for m in seeds] or row['incidence_orbits']!=len(seeds) or row['incidences']!=len(new) or row['total_incidences']!=len(all_masks) or row['total_graphs']!=sum(map(count,all_masks)) or row['graphs']!=sum(map(count,new)) or row['labeled']!=sum(multiplicity(m)*count(m) for m in new) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable'] or row['colorings']!=row['graph_orbits'] or row['covered_overfull'] or row['covered_disconnected']:
            raise RuntimeError('R61 disjoint orbit coverage mismatch')
        seen|=new;total+=row['graphs']
    if not seen<all_masks or total!=sum(map(count,seen)):raise RuntimeError('R61 cumulative orbit coverage mismatch')
    g=result['graph'];a=result['actual']
    if g['critical_preserved']!=g['critical'] or g['val_graphs']!=g['critical']+g['ordinary']+g['noncritical_class2'] or not g['critical']<=g['new_graphs']<=g['cut_graphs']<=g['old_graphs'] or not g['new_orientations']<=g['cut_orientations']<=g['old_orientations']<=g['orientations'] or g['trees_tested']!=sum(g.get('tree_result_'+str(i),0) for i in range(7)) or g['partition_queries']!=sum(g.get('partition_stage_'+str(i),0) for i in range(4)) or any(g.get('partition_stage_'+str(i),0)!=g.get('tree_result_'+str(i+3),0) for i in range(4)):
        raise RuntimeError('R61 graph screen coverage mismatch')
    if a['critical_closed']!=2*a['critical'] or a['even']+a['odd']!=a['closed'] or a['actual_direct_partition']!=a['actual_tree_verified'] or a['actual_tree_verified']!=a['tree'] or a['tree']>a['closed'] or a['partition_witnesses']!=a['tree']:
        raise RuntimeError('R61 actual tree coverage mismatch')
    print(f'[R61 PASS] 19/21 complete quintic order-twelve profiles; {total:,}/{r["total_graphs"]:,} configurations of (3,3,3), {r["colorings"]:,} new representative colorings; {g["partition_queries"]:,} independently compared exact partition queries; {g["cut_graphs"]-g["new_graphs"]} additional graph exclusions, {g["cut_orientations"]-g["new_orientations"]} additional oriented-edge exclusions; {a["actual_tree_verified"]} actual tree witnesses, {a["critical"]} sampled critical deletions preserved. No new Lean promotion.',flush=True)

def verify_hall_hypergraph():
    result=hall_hypergraph_run()
    expected=json.loads((ROOT/'results/R62.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R62 exact ledger mismatch')
    from hall_hypergraph_checks import TARGET,SELECTED
    from hall_partition_checks import SELECTED as R61
    from hall_cut_checks import SELECTED as R60
    from paired_hall_checks import SELECTED as R58
    from hall_tree_checks import SELECTED as R59
    from quintic_profile_checks import incidence
    from quintic_orbit_checks import perms,image
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    all_masks=set(incidence(TARGET,9,TARGET))
    expand=lambda seeds:{tuple(sorted(image(x,q) for x in m)) for m in seeds for q in perms(TARGET)}
    count=lambda m:degree_count(tuple(sorted(5-x.bit_count() for x in m)))
    prior=[json.loads((ROOT/f'results/R{rev}.json').read_text(encoding='utf-8'))['partial'][0] for rev in (58,59,60,61)]
    if len(result['partial'])!=1:raise RuntimeError('R62 partial profile row count')
    r=result['partial'][0];seen=set();total=0
    for row,seeds in zip(prior+[r],(R58,R59,R60,R61,SELECTED)):
        new=expand(seeds)
        if seen&new or not new<=all_masks or tuple(row['low'])!=TARGET or row['selected']!=[list(m) for m in seeds] or row['incidence_orbits']!=len(seeds) or row['incidences']!=len(new) or row['total_incidences']!=len(all_masks) or row['total_graphs']!=sum(map(count,all_masks)) or row['graphs']!=sum(map(count,new)) or row['labeled']!=sum(multiplicity(m)*count(m) for m in new) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable'] or row['colorings']!=row['graph_orbits'] or row['covered_overfull'] or row['covered_disconnected']:
            raise RuntimeError('R62 disjoint orbit coverage mismatch')
        seen|=new;total+=row['graphs']
    if not seen<all_masks or total!=sum(map(count,seen)):raise RuntimeError('R62 cumulative orbit coverage mismatch')
    g=result['graph'];a=result['actual'];b=result['abstract']
    p=json.loads((ROOT/'results/R59.json').read_text(encoding='utf-8'))['graph']
    if g['graph_stage_0']!=p['tree_graphs'] or g['orientation_stage_0']!=p['tree_orientations'] or g['critical_preserved']!=g['critical'] or g['exact_sets']+g['bypassed_sets']!=g['baseline_sets']:
        raise RuntimeError('R62 baseline or coverage mismatch')
    for key in ('set','orientation','graph'):
        if any(g[f'{key}_stage_{i}']<g[f'{key}_stage_{i+1}'] for i in range(3)):raise RuntimeError('R62 stage monotonicity')
    if a['critical_closed']!=2*a['critical'] or a['closed']!=a['hypergraphs'] or a['domain_verified']!=a['hypergraphs'] or b['profiles']!=sum((r-1)**r for r in range(2,6)) or not b['mass_only_rejected']:
        raise RuntimeError('R62 actual or abstract coverage mismatch')
    print(f'[R62 PASS] 19/21 complete quintic order-twelve profiles; {total:,}/{r["total_graphs"]:,} configurations of (3,3,3), {r["colorings"]:,} new representative colorings; {b["mass_only_rejected"]} mass-admissible abstract profiles rejected, {g["orientation_stage_0"]-g["orientation_stage_3"]} additional orientations excluded relative to R59, {a["hypergraphs"]} actual Hall witnesses, {a["critical"]} sampled critical deletions preserved. No new Lean promotion.',flush=True)

def verify_hall_free_palette():
    result=hall_free_palette_run()
    expected=json.loads((ROOT/'results/R63.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R63 exact ledger mismatch')
    from hall_free_palette_checks import TARGET,SELECTED
    from hall_hypergraph_checks import SELECTED as R62
    from hall_partition_checks import SELECTED as R61
    from hall_cut_checks import SELECTED as R60
    from paired_hall_checks import SELECTED as R58
    from hall_tree_checks import SELECTED as R59
    from quintic_profile_checks import incidence
    from quintic_orbit_checks import perms,image
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    all_masks=set(incidence(TARGET,9,TARGET))
    expand=lambda seeds:{tuple(sorted(image(x,q) for x in m)) for m in seeds for q in perms(TARGET)}
    count=lambda m:degree_count(tuple(sorted(5-x.bit_count() for x in m)))
    prior=[json.loads((ROOT/f'results/R{rev}.json').read_text(encoding='utf-8'))['partial'][0] for rev in (58,59,60,61,62)]
    if len(result['partial'])!=1:raise RuntimeError('R63 partial profile row count')
    r=result['partial'][0];seen=set();total=0
    for row,seeds in zip(prior+[r],(R58,R59,R60,R61,R62,SELECTED)):
        new=expand(seeds)
        if seen&new or not new<=all_masks or tuple(row['low'])!=TARGET or row['selected']!=[list(m) for m in seeds] or row['incidence_orbits']!=len(seeds) or row['incidences']!=len(new) or row['total_incidences']!=len(all_masks) or row['total_graphs']!=sum(map(count,all_masks)) or row['graphs']!=sum(map(count,new)) or row['labeled']!=sum(multiplicity(m)*count(m) for m in new) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable'] or row['colorings']!=row['graph_orbits'] or row['covered_overfull'] or row['covered_disconnected']:
            raise RuntimeError('R63 disjoint orbit coverage mismatch')
        seen|=new;total+=row['graphs']
    if seen!=all_masks or total!=sum(map(count,seen)):raise RuntimeError('R63 cumulative orbit coverage mismatch')
    if total!=r['total_graphs'] or sum(row['incidence_orbits'] for row in prior+[r])!=8 or sum(row['ordered'] for row in prior+[r])!=r['total_ordered']:
        raise RuntimeError('R63 complete profile coverage mismatch')
    g=result['graph'];a=result['actual'];b=result['abstract'];t=result['targeted']
    for key in ('set','orientation','graph'):
        if any(g[f'{key}_stage_{i}']<g[f'{key}_stage_{i+1}'] for i in range(4)):raise RuntimeError('R63 stage monotonicity')
    if g['critical']!=g['critical_preserved'] or g['exact_sets']+g.get('bypassed_sets',0)!=g['baseline_sets'] or g['free_domain_queries']!=sum(g.get('free_result_'+str(i),0) for i in range(4)):
        raise RuntimeError('R63 graph coverage mismatch')
    p=json.loads((ROOT/'results/R62.json').read_text(encoding='utf-8'))['actual']
    if any(a[key]!=p[key] for key in p) or a['free_verified']!=a['hypergraphs'] or a['critical_closed']!=2*a['critical'] or b['cases']!=sum(4*(1<<(1<<u)) for u in range(1,4)) or not b['count_only_false_positive'] or sum(t['list_sizes'])<=2*(len(t['list_sizes'])-1) or t['metrics']['actual_free_colors']!=1:
        raise RuntimeError('R63 actual or abstract coverage mismatch')
    print(f'[R63 PASS] 20/21 complete quintic order-twelve profiles; ALL {total:,} configurations of (3,3,3), {r["colorings"]:,} new representative colorings; {g["set_stage_3"]-g["set_stage_4"]} additional candidate Hall sets and {g["orientation_stage_3"]-g["orientation_stage_4"]} orientations rejected in reduced sample; {a["free_verified"]} actual Hall witnesses and {a["critical"]} critical deletions preserved. No new Lean promotion.',flush=True)

def verify_hall_joint_packing():
    result=hall_joint_packing_run()
    expected=json.loads((ROOT/'results/R64.json').read_text(encoding='utf-8'))
    if result!={k:v for k,v in expected.items() if k!='cover'}:
        raise RuntimeError('R64 exact ledger mismatch')
    from quintic_profile_checks import profiles,low_catalog,incidence,ordered_count,bounds
    from critical_checks import degrees
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    required={ds for ds,c,h in profiles(5,12)}
    old=[r for rev in (47,51,52,53,54,55,56) for r in json.loads((ROOT/f'results/R{rev}.json').read_text(encoding='utf-8'))['twelve']]
    partial=[r for rev in range(58,64) for r in json.loads((ROOT/f'results/R{rev}.json').read_text(encoding='utf-8'))['partial']]
    covered={tuple(r['low']) for r in old};final=result['twelve']
    if len(old)!=19 or len(covered)!=19 or len(partial)!=6 or any(tuple(r['low'])!=(3,3,3) for r in partial) or len(final)!=1 or tuple(final[0]['low'])!=(4,4,4,4):
        raise RuntimeError('R64 profile coverage mismatch')
    if covered & {(3,3,3),(4,4,4,4)} or covered|{(3,3,3),(4,4,4,4)}!=required or len(required)!=21:
        raise RuntimeError('R64 full profile coverage mismatch')
    if sum(r['graphs'] for r in partial)!=partial[-1]['total_graphs'] or sum(r['incidence_orbits'] for r in partial)!=8 or sum(r['ordered'] for r in partial)!=partial[-1]['total_ordered']:
        raise RuntimeError('R64 prior orbit ledger mismatch')
    r=final[0];ds=tuple(r['low']);c=r['major'];ng=nl=no=ni=0
    for low,_ in low_catalog(ds,12):
        h=degrees(len(ds),low)
        if not bounds(5,ds,c,h):continue
        target=tuple(d-x for d,x in zip(ds,h))
        no+=ordered_count(ds,c,target)
        for m in incidence(ds,c,target):
            ni+=1;g=degree_count(tuple(sorted(5-x.bit_count() for x in m)))
            ng+=g;nl+=g*multiplicity(m)
    if (ng,nl,no,ni)!=(r['graphs'],r['labeled'],r['ordered'],r['incidences']):
        raise RuntimeError('R64 independent complete incidence count mismatch')
    rows=old+partial+final
    for row in rows:
        if row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable'] or row['colorings']!=row['graph_orbits'] or row['covered_overfull'] or row['covered_disconnected']:
            raise RuntimeError('R64 coloring coverage mismatch')
    cover={'required':len(required),'covered':len(covered)+2,**{key:sum(r[key] for r in rows) for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')}}
    if cover!=expected['cover']:raise RuntimeError('R64 complete coverage ledger mismatch')
    g=result['graph'];a=result['actual'];b=result['abstract'];t=result['targeted'];p=json.loads((ROOT/'results/R63.json').read_text(encoding='utf-8'))
    for key in ('set','orientation','graph'):
        if any(g[f'{key}_stage_{i}']!=p['graph'][f'{key}_stage_{i}'] for i in range(5)) or g[f'{key}_stage_5']>g[f'{key}_stage_4']:
            raise RuntimeError('R64 baseline or monotonicity mismatch')
    if g['critical_preserved']!=g['critical'] or g['joint_queries']!=g['set_stage_4'] or g['joint_feasible']!=g['set_stage_5'] or any(a[key]!=p['actual'][key] for key in p['actual']) or a['actual_joint']!=a['hypergraphs'] or t['metrics']['actual_joint']!=1 or b['strict']!=b['old_feasible']-b['joint_feasible']:
        raise RuntimeError('R64 independent packing coverage mismatch')
    print(f'[R64 PASS] ALL {cover["covered"]}/{cover["required"]} quintic order-twelve profiles, {cover["graphs"]:,} configurations, {cover["colorings"]:,} verified representative colorings; {g["set_stage_4"]-g["set_stage_5"]} additional Hall sets rejected, {a["actual_joint"]} actual Hall witnesses preserved. Conditional on Vizing premises; no new Lean promotion.',flush=True)

def verify_balanced_star_quota():
    result=balanced_star_quota_run()
    expected=json.loads((ROOT/'results/R65.json').read_text(encoding='utf-8'))
    if result!={k:v for k,v in expected.items() if k!='cover'}:raise RuntimeError('R65 exact ledger mismatch')
    from balanced_star_quota_checks import NEW_TARGETS
    from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
    from critical_checks import degrees
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    required={ds for ds,c,h in profiles(5,13)};rows=result['thirteen'];covered={tuple(r['low']) for r in rows}
    if len(required)!=29 or covered!=NEW_TARGETS or not covered<=required or len(rows)!=len(covered):raise RuntimeError('R65 profile coverage mismatch')
    for row in rows:
        ds=tuple(row['low']);c=row['major'];ng=nl=no=ni=0
        for low,_ in low_catalog(ds,13):
            h=degrees(len(ds),low)
            if not bounds(5,ds,c,h):continue
            target=tuple(d-x for d,x in zip(ds,h));no+=ordered_count(ds,c,target)
            for m in incidence(ds,c,target):
                ni+=1;g=degree_count(tuple(sorted(5-x.bit_count() for x in m)));ng+=g;nl+=g*multiplicity(m)
        if (ng,nl,no,ni)!=(row['graphs'],row['labeled'],row['ordered'],row['incidences']) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable']+row['covered_disconnected']+row['covered_overfull'] or row['colorings']>row['graph_orbits']:
            raise RuntimeError('R65 independent coverage mismatch')
    cover={'required':len(required),'covered':len(covered),'structural_exclusions':sum(not x['graphs'] for x in rows),**{key:sum(x[key] for x in rows) for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')}}
    if cover!=expected['cover']:raise RuntimeError('R65 coverage ledger mismatch')
    g=result['graph'];a=result['actual'];b=result['abstract'];p=json.loads((ROOT/'results/R64.json').read_text(encoding='utf-8'))
    for key in ('set','orientation','graph'):
        if any(g[f'{key}_stage_{i}']!=p['graph'][f'{key}_stage_{i}'] for i in range(6)) or g[f'{key}_stage_6']>g[f'{key}_stage_5']:raise RuntimeError('R65 baseline or monotonicity mismatch')
    if g['critical']!=g['critical_preserved'] or g['balanced_queries']!=g['set_stage_5'] or g['balanced_feasible']!=g['set_stage_6'] or g['balanced_queries']!=g['balanced_feasible']+g['empty_domains']+g['quota_rejected'] or any(a[key]!=p['actual'][key] for key in p['actual']) or a['balanced_feasible']!=a['hypergraphs'] or b['strict']!=b['old_feasible']-b['joint_feasible']:raise RuntimeError('R65 quota coverage mismatch')
    print(f'[R65 PASS] {cover["covered"]}/{cover["required"]} quintic order-thirteen profiles; {cover["graphs"]:,} configurations, {cover["colorings"]:,} verified representative colorings; {g["set_stage_5"]-g["set_stage_6"]} additional Hall sets and {g["orientation_stage_5"]-g["orientation_stage_6"]} orientations rejected, {a["balanced_feasible"]} actual witnesses preserved. Conditional on Vizing premises; no new Lean promotion.',flush=True)

def verify_balanced_partition():
    result=balanced_partition_run()
    expected=json.loads((ROOT/'results/R66.json').read_text(encoding='utf-8'))
    if result!={k:v for k,v in expected.items() if k!='cover'}:raise RuntimeError('R66 exact ledger mismatch')
    from balanced_partition_checks import TARGETS
    from balanced_star_quota_checks import NEW_TARGETS
    from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
    from critical_checks import degrees
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    required={ds for ds,c,h in profiles(5,13)};rows=result['thirteen'];covered={tuple(r['low']) for r in rows}
    if len(required)!=29 or covered!=TARGETS or covered&NEW_TARGETS or not covered<=required or len(rows)!=len(covered):raise RuntimeError('R66 profile coverage mismatch')
    for row in rows:
        ds=tuple(row['low']);c=row['major'];ng=nl=no=ni=0
        for low,_ in low_catalog(ds,13):
            h=degrees(len(ds),low)
            if not bounds(5,ds,c,h):continue
            target=tuple(d-x for d,x in zip(ds,h));no+=ordered_count(ds,c,target)
            for m in incidence(ds,c,target):
                ni+=1;g=degree_count(tuple(sorted(5-x.bit_count() for x in m)));ng+=g;nl+=g*multiplicity(m)
        if (ng,nl,no,ni)!=(row['graphs'],row['labeled'],row['ordered'],row['incidences']) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable']+row['covered_disconnected']+row['covered_overfull'] or row['colorings']>row['graph_orbits']:
            raise RuntimeError('R66 independent coverage mismatch')
    prior=json.loads((ROOT/'results/R65.json').read_text(encoding='utf-8'))
    allrows=prior['thirteen']+rows;allcovered={tuple(r['low']) for r in allrows}
    if len(allcovered)!=len(allrows) or len(allcovered)!=12:raise RuntimeError('R66 disjoint cumulative coverage')
    cover={'required':len(required),'covered':len(allcovered),'structural_exclusions':sum(not x['graphs'] for x in allrows),**{key:sum(x[key] for x in allrows) for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')}}
    if cover!=expected['cover']:raise RuntimeError('R66 coverage ledger mismatch')
    g=result['graph'];a=result['actual'];b=result['abstract'];p=prior
    for key in ('set','orientation','graph'):
        if any(g[f'{key}_stage_{i}']!=p['graph'][f'{key}_stage_{i}'] for i in range(7)) or g[f'{key}_stage_7']>g[f'{key}_stage_6']:raise RuntimeError('R66 baseline or monotonicity mismatch')
    if g['critical']!=g['critical_preserved'] or g['exact_partition_queries']!=g['set_stage_6'] or g['exact_partition_feasible']!=g['set_stage_7'] or g['partition_oracles']!=g['exact_partition_queries'] or any(a[key]!=p['actual'][key] for key in p['actual']) or a['exact_partition_feasible']!=a['hypergraphs'] or a['partition_oracles']!=a['exact_partition_queries'] or b['strict']!=b['old']-b['new'] or b['partition_oracles']!=b['cases']:raise RuntimeError('R66 partition coverage mismatch')
    print(f'[R66 PASS] {cover["covered"]}/{cover["required"]} quintic order-thirteen profiles; {cover["graphs"]:,} cumulative configurations, {cover["colorings"]:,} verified representative colorings; {g["set_stage_6"]-g["set_stage_7"]} additional Hall sets and {g["orientation_stage_6"]-g["orientation_stage_7"]} orientations rejected, {a["exact_partition_feasible"]} actual witnesses preserved. Conditional on Vizing premises; no new Lean promotion.',flush=True)

def verify_swap_closed_partition():
    result=swap_closed_partition_run()
    expected=json.loads((ROOT/'results/R67.json').read_text(encoding='utf-8'))
    if result!={k:v for k,v in expected.items() if k!='cover'}:raise RuntimeError('R67 exact ledger mismatch')
    from swap_closed_partition_checks import TARGETS
    from balanced_partition_checks import TARGETS as OLD_TARGETS
    from balanced_star_quota_checks import NEW_TARGETS
    from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
    from critical_checks import degrees
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    required={ds for ds,c,h in profiles(5,13)};rows=result['thirteen'];covered={tuple(r['low']) for r in rows}
    if len(required)!=29 or covered!=TARGETS or covered&(NEW_TARGETS|OLD_TARGETS) or not covered<=required or len(rows)!=len(covered):raise RuntimeError('R67 profile coverage mismatch')
    for row in rows:
        ds=tuple(row['low']);c=row['major'];ng=nl=no=ni=0
        for low,_ in low_catalog(ds,13):
            h=degrees(len(ds),low)
            if not bounds(5,ds,c,h):continue
            target=tuple(d-x for d,x in zip(ds,h));no+=ordered_count(ds,c,target)
            for m in incidence(ds,c,target):
                ni+=1;g=degree_count(tuple(sorted(5-x.bit_count() for x in m)));ng+=g;nl+=g*multiplicity(m)
        if (ng,nl,no,ni)!=(row['graphs'],row['labeled'],row['ordered'],row['incidences']) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable']+row['covered_disconnected']+row['covered_overfull'] or row['colorings']>row['graph_orbits']:
            raise RuntimeError('R67 independent coverage mismatch')
    prior=json.loads((ROOT/'results/R66.json').read_text(encoding='utf-8'))
    earlier=json.loads((ROOT/'results/R65.json').read_text(encoding='utf-8'))
    allrows=earlier['thirteen']+prior['thirteen']+rows;allcovered={tuple(r['low']) for r in allrows}
    if len(allcovered)!=len(allrows) or len(allcovered)!=14:raise RuntimeError('R67 disjoint cumulative coverage')
    cover={'required':len(required),'covered':len(allcovered),'structural_exclusions':sum(not x['graphs'] for x in allrows),**{key:sum(x[key] for x in allrows) for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')}}
    if cover!=expected['cover']:raise RuntimeError('R67 coverage ledger mismatch')
    g=result['graph'];a=result['actual']
    for key in ('set','orientation','graph'):
        if any(g[f'{key}_stage_{i}']!=prior['graph'][f'{key}_stage_{i}'] for i in range(8)) or g[f'{key}_stage_8']>g[f'{key}_stage_7']:raise RuntimeError('R67 baseline or monotonicity mismatch')
    if g['critical']!=g['critical_preserved'] or g['closed_partition_queries']!=g['set_stage_7'] or g['closed_partition_feasible']!=g['set_stage_8'] or g['closed_oracles']!=g['closed_partition_queries']:raise RuntimeError('R67 graph closure coverage mismatch')
    for row in (g,a):
        if row['closure_queries']!=row['closed_partitions']+row['extension_lifts'] or row['hall_oracles']!=row['swaps']+row['closure_queries']:raise RuntimeError('R67 swap coverage mismatch')
    if a['actual_critical_closed']!=2*a['critical'] or a['critical']!=prior['actual']['critical'] or a['hypergraphs']!=prior['actual']['hypergraphs'] or a['actual_closed']+a['actual_recovered']!=a['hypergraphs'] or a['actual_recovered']!=a['extension_lifts']:raise RuntimeError('R67 actual closure coverage mismatch')
    print(f'[R67 PASS] {cover["covered"]}/{cover["required"]} quintic order-thirteen profiles; {cover["graphs"]:,} cumulative configurations, {cover["colorings"]:,} verified representative colorings; {g["set_stage_7"]-g["set_stage_8"]} further Hall sets and {g["orientation_stage_7"]-g["orientation_stage_8"]} orientations rejected; {a["actual_critical_closed"]} critical orientations preserved. Conditional on Vizing premises; no new Lean promotion.',flush=True)

def verify_kempe_radius():
    result=kempe_radius_run()
    expected=json.loads((ROOT/'results/R68.json').read_text(encoding='utf-8'))
    if result!={k:v for k,v in expected.items() if k!='cover'}:raise RuntimeError('R68 exact ledger mismatch')
    from kempe_radius_checks import TARGETS,RADIUS
    from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
    from critical_checks import degrees
    from strip_checks import degree_count
    from quartic_profile_checks import multiplicity
    required={ds for ds,c,h in profiles(5,13)};rows=result['thirteen'];covered={tuple(r['low']) for r in rows}
    if len(required)!=29 or covered!=TARGETS or not covered<=required or len(rows)!=len(covered):raise RuntimeError('R68 profile coverage mismatch')
    for row in rows:
        ds=tuple(row['low']);c=row['major'];ng=nl=no=ni=0
        for low,_ in low_catalog(ds,13):
            h=degrees(len(ds),low)
            if not bounds(5,ds,c,h):continue
            target=tuple(d-x for d,x in zip(ds,h));no+=ordered_count(ds,c,target)
            for m in incidence(ds,c,target):
                ni+=1;g=degree_count(tuple(sorted(5-x.bit_count() for x in m)));ng+=g;nl+=g*multiplicity(m)
        if (ng,nl,no,ni)!=(row['graphs'],row['labeled'],row['ordered'],row['incidences']) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable']+row['covered_disconnected']+row['covered_overfull'] or row['colorings']>row['graph_orbits']:raise RuntimeError('R68 independent coverage mismatch')
    earlier=[json.loads((ROOT/f'results/R{i}.json').read_text(encoding='utf-8')) for i in (65,66,67)]
    allrows=[r for p in earlier for r in p['thirteen']]+rows;allcovered={tuple(r['low']) for r in allrows}
    if len(allcovered)!=len(allrows) or len(allcovered)!=15 or not allcovered<=required:raise RuntimeError('R68 disjoint cumulative coverage')
    cover={'required':len(required),'covered':len(allcovered),'structural_exclusions':sum(not x['graphs'] for x in allrows),**{key:sum(x[key] for x in allrows) for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')}}
    if cover!=expected['cover']:raise RuntimeError('R68 coverage ledger mismatch')
    g=result['graph'];a=result['actual'];o=result['oracle'];prior=earlier[-1]
    for key in ('graph','actual'):
        if any(result[key].get(k)!=v for k,v in prior[key].items()):raise RuntimeError('R68 R67 baseline mismatch')
    for key in ('set','orientation','graph'):
        if g[f'{key}_stage_9']>g[f'{key}_stage_8']:raise RuntimeError('R68 monotonicity mismatch')
    if g['critical']!=g['critical_preserved'] or g['radius_closed_partition_queries']!=g['set_stage_8'] or g['radius_closed_partition_feasible']!=g['set_stage_9'] or g['radius_closed_oracles']!=g['radius_closed_partition_queries']:raise RuntimeError('R68 partition coverage mismatch')
    for row in (g,a):
        if row['radius_queries']!=row['radius_closed']+row['radius_lifts'] or row['radius_states']!=sum(row.get(f'radius_depth_{i}',0) for i in range(RADIUS+1)) or row['radius_lifts']!=sum(row.get(f'radius_lift_depth_{i}',0) for i in range(RADIUS+1)) or row['radius_exhausted_components']>row['radius_closed']:raise RuntimeError('R68 reachability coverage mismatch')
    if a['radius_actual_closed']+a['radius_actual_recovered']!=a['actual_closed'] or a['radius_actual_recovered']!=a['radius_lifts'] or a['radius_critical_closed']!=2*a['critical'] or a['radius_queries']!=a['actual_closed'] or a['radius_actual_closed']!=a['radius_closed'] or o['cases']!=o['closed']+sum(o.get(f'depth_{i}',0) for i in range(RADIUS+1)):raise RuntimeError('R68 actual or oracle coverage mismatch')
    print(f'[R68 PASS] {cover["covered"]}/{cover["required"]} quintic order-thirteen profiles; {cover["graphs"]:,} cumulative configurations, {cover["colorings"]:,} verified representative colorings; {g["set_stage_8"]-g["set_stage_9"]} further Hall sets and {g["orientation_stage_8"]-g["orientation_stage_9"]} orientations rejected; {a["radius_critical_closed"]} critical orientations preserved. Conditional on Vizing premises; no new Lean promotion.',flush=True)

def verify_palette_blocks():
    result=palette_block_run()
    expected=json.loads((ROOT/'results/R69.json').read_text(encoding='utf-8'))
    if result!={k:v for k,v in expected.items() if k!='cover'}:raise RuntimeError('R69 exact ledger mismatch')
    from palette_block_checks import TARGET,SEEDS,palette_partitions
    from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
    from critical_checks import degrees
    from strip_checks import degree_count
    from itertools import permutations
    from collections import Counter
    from math import factorial,prod
    required={ds for ds,c,h in profiles(5,13)}
    prior=json.loads((ROOT/'results/R68.json').read_text(encoding='utf-8'))['cover']
    earlier=[json.loads((ROOT/f'results/R{i}.json').read_text(encoding='utf-8')) for i in range(65,69)]
    completed={tuple(r['low']) for p in earlier for r in p['thirteen']}
    if len(required)!=29 or len(completed)!=15 or TARGET not in required-completed:raise RuntimeError('R69 prior cover mismatch')
    rows=result['partial']
    if len(rows)!=1 or tuple(rows[0]['low'])!=TARGET:raise RuntimeError('R69 target mismatch')
    row=rows[0];r=len(TARGET);c=13-r
    # Independently transport low labels and count ordered major arrangements.
    autos=tuple(p for p in permutations(range(r)) if all(TARGET[i]==TARGET[p[i]] for i in range(r)))
    def permute(m,p):return sum(1<<p[i] for i in range(r) if m>>i&1)
    selected=set()
    for seed in SEEDS:
        orb={tuple(sorted(permute(m,p) for m in seed)) for p in autos}
        if selected&orb:raise RuntimeError('R69 overlapping incidence orbits')
        selected|=orb
    all_graphs=all_orbits=0;allowed=set();full_ordered=0
    for low,_ in low_catalog(TARGET,13):
        h=degrees(r,low)
        if not bounds(5,TARGET,c,h):continue
        target=tuple(d-x for d,x in zip(TARGET,h));masks=set(incidence(TARGET,c,target))
        all_graphs+=sum(degree_count(tuple(sorted(5-m.bit_count() for m in a))) for a in masks)
        full_ordered+=ordered_count(TARGET,c,target)
        if not low:allowed|=masks
        all_orbits+=len(masks)
    if not selected<=allowed:raise RuntimeError('R69 selected incidence invalid')
    ng=no=nl=0
    for a in selected:
        count=degree_count(tuple(sorted(5-m.bit_count() for m in a)))
        mult=factorial(c)//prod(factorial(t) for t in Counter(a).values())
        ng+=count;no+=mult;nl+=count*mult
    if (ng,no,nl,len(selected),len(SEEDS))!=(row['graphs'],row['ordered'],row['labeled'],row['incidences'],row['incidence_orbits']) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable']+row['covered_disconnected']+row['covered_overfull'] or row['graph_orbits']!=row['colorings'] or ng>=all_graphs:raise RuntimeError('R69 independent partial orbit coverage mismatch')
    cover=dict(prior)
    for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull'):cover[key]+=row[key]
    cover.update(partial_profile=list(TARGET),partial_graphs=ng,partial_total_graphs=all_graphs,partial_incidence_masks=len(selected),partial_total_incidence_masks=all_orbits,partial_full_ordered=full_ordered)
    if cover!=expected['cover']:raise RuntimeError('R69 cumulative ledger mismatch')
    o=result['oracle'];a=result['critical']
    if o['cases']!=o['direct']+o['recoverable']+o['blocked'] or o['recoverable']!=o['radius_recovered']+o['radius_only_block_recovered'] or a['critical']!=a['critical_preserved'] or a['critical']!=a['blocked'] or a['recoverable'] or a['direct'] or any(not 0<z['deficient_cut_rows']<=z['hall_cut_rows'] for z in (o,a)):raise RuntimeError('R69 block control coverage mismatch')
    for k,bell in enumerate((1,1,2,5,15,52)):
        parts=palette_partitions(k)
        if len(parts)!=bell or len(set(parts))!=bell or any(sum(B.bit_count() for B in p)!=k or sum(p)!=(1<<k)-1 for p in parts):raise RuntimeError('R69 palette partition coverage mismatch')
    print(f'[R69 PASS] {cover["covered"]}/{cover["required"]} complete quintic order-thirteen profiles; {ng:,}/{all_graphs:,} configurations in partial profile {TARGET}; {cover["graphs"]:,} cumulative configurations; {o["oracle_queries"]+a["oracle_queries"]:,} block permutation comparisons; {a["critical_preserved"]} critical orientations preserved. Conditional on Vizing premises; no new Lean promotion.',flush=True)

def verify_palette_deficits():
    result=palette_deficit_run()
    expected=json.loads((ROOT/'results/R70.json').read_text(encoding='utf-8'))
    if result!={k:v for k,v in expected.items() if k!='cover'}:raise RuntimeError('R70 exact ledger mismatch')
    from palette_deficit_checks import TARGET,SEEDS
    from palette_block_checks import SEEDS as OLD_SEEDS
    from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
    from critical_checks import degrees
    from strip_checks import degree_count
    from itertools import permutations
    from collections import Counter
    from math import factorial,prod
    prior=json.loads((ROOT/'results/R69.json').read_text(encoding='utf-8'))
    required={ds for ds,c,h in profiles(5,13)}
    earlier=[json.loads((ROOT/f'results/R{i}.json').read_text(encoding='utf-8')) for i in range(65,69)]
    completed={tuple(r['low']) for p in earlier for r in p['thirteen']}
    if len(required)!=29 or len(completed)!=15 or TARGET not in required-completed:raise RuntimeError('R70 prior cover mismatch')
    r=len(TARGET);c=13-r;autos=tuple(p for p in permutations(range(r)) if all(TARGET[i]==TARGET[p[i]] for i in range(r)))
    def orbit(seed):return {tuple(sorted(sum(1<<p[i] for i in range(r) if m>>i&1) for m in seed)) for p in autos}
    old=set();new=set()
    for seed in OLD_SEEDS:
        o=orbit(seed)
        if old&o:raise RuntimeError('R70 overlapping old orbit')
        old|=o
    for seed in SEEDS:
        o=orbit(seed)
        if (old|new)&o:raise RuntimeError('R70 overlapping new orbit')
        new|=o
    allowed=set();total=0;full_ordered=0;total_masks=0
    for low,_ in low_catalog(TARGET,13):
        h=degrees(r,low)
        if not bounds(5,TARGET,c,h):continue
        target=tuple(d-x for d,x in zip(TARGET,h));a=set(incidence(TARGET,c,target))
        total+=sum(degree_count(tuple(sorted(5-m.bit_count() for m in z))) for z in a)
        full_ordered+=ordered_count(TARGET,c,target);total_masks+=len(a)
        if not low:allowed|=a
    if not (old|new)<=allowed:raise RuntimeError('R70 inadmissible incidence')
    def counts(a):
        ng=no=nl=0
        for z in a:
            count=degree_count(tuple(sorted(5-m.bit_count() for m in z)))
            mult=factorial(c)//prod(factorial(t) for t in Counter(z).values())
            ng+=count;no+=mult;nl+=count*mult
        return ng,no,nl
    oldrow=prior['partial'][0];ng,no,nl=counts(old)
    if (ng,no,nl,len(old))!=(oldrow['graphs'],oldrow['ordered'],oldrow['labeled'],oldrow['incidences']):raise RuntimeError('R70 old coverage mismatch')
    rows=result['partial']
    if len(rows)!=1 or tuple(rows[0]['low'])!=TARGET:raise RuntimeError('R70 target mismatch')
    row=rows[0];ng,no,nl=counts(new)
    if (ng,no,nl,len(new),len(SEEDS))!=(row['graphs'],row['ordered'],row['labeled'],row['incidences'],row['incidence_orbits']) or row['ordered']!=row['independent_ordered'] or row['labeled']!=row['independent_labeled'] or row['graphs']!=row['covered_colorable']+row['covered_disconnected']+row['covered_overfull'] or row['graph_orbits']!=row['colorings']:raise RuntimeError('R70 independent orbit coverage mismatch')
    cover=dict(prior['cover'])
    for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull'):cover[key]+=row[key]
    cover.update(partial_graphs=counts(old|new)[0],partial_incidence_masks=len(old|new),partial_incidence_orbits=len(OLD_SEEDS)+len(SEEDS),partial_total_graphs=total,partial_total_incidence_masks=total_masks,partial_full_ordered=full_ordered)
    if cover!=expected['cover'] or cover['partial_graphs']>=total:raise RuntimeError('R70 cumulative ledger mismatch')
    o=result['oracle'];a=result['critical'];z=result['abstract']
    for t in (o,a):
        if t['cases']!=t['direct']+t['obstructed'] or not t['pair_recoverable']<=t['recoverable']<=t['single_row_possible']<=t['obstructed']:raise RuntimeError('R70 repair coverage mismatch')
    if o['lifts']!=o['recoverable'] or a['critical_preserved']!=a['cases'] or a['cases']!=prior['critical']['critical_preserved'] or a['recoverable'] or a['direct'] or a['graphs']!=prior['critical']['graphs'] or not z['feasible']<=z['single_row_possible']<=z['cases']:raise RuntimeError('R70 critical or abstract control coverage mismatch')
    print(f'[R70 PASS] {cover["covered"]}/{cover["required"]} complete quintic order-thirteen profiles; {cover["partial_graphs"]:,}/{total:,} configurations in partial profile {TARGET}; {cover["graphs"]:,} cumulative configurations; {o["partition_checks"]+a["partition_checks"]:,} partition comparisons; {a["critical_preserved"]} critical orientations preserved. Conditional on Vizing premises; no new Lean promotion.',flush=True)

def verify_batch_seven():
    result=batch_seven_run()
    expected=json.loads((ROOT/'results/R71.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R71 exact consolidation ledger mismatch')
    c=result['critical'];o=result['oracle'];a=result['abstract']
    for v in (c,o,a):
        if v['cases']!=v['cores']+v.get('direct',0)+v['feasible'] or v['cores']!=v['additive_obstruction']+v['capped_only_obstruction']:
            raise RuntimeError('R71 incomplete obstruction coverage')
    if c['critical_preserved']!=192 or c['feasible'] or c['joint_only_core']!=7:
        raise RuntimeError('R71 critical preservation failure')
    if o['joint_only_core']!=3 or a['capped_only_obstruction']!=89:
        raise RuntimeError('R71 strict obstruction controls changed')
    print('[R71 PASS] '+json.dumps(result,sort_keys=True)+'; Lean certification requires unchanged full gate.',flush=True)

def verify_r72_sum_repair():
    # Exact finite-domain regression for the three repaired Lean statements.
    # This tests mathematics, not Lean elaboration; the full gate is still required.
    balanced = gain = repair = 0
    for k in range(4):
        for a in range(4):
            slots = [(m,e,l) for m,e,l in product(range(4),repeat=3) if m+e==a+l]
            for rows in product(slots,repeat=k):
                sm=sum(m for m,e,l in rows); se=sum(e for m,e,l in rows)
                sl=sum(l for m,e,l in rows)
                b=sm+se-k*a
                if b<0 or sl!=b:
                    raise RuntimeError('R72 balanced finite sum failed')
                balanced+=1
    slots=[(u,c) for c in range(5) for u in range(c+1)]
    for p in range(4):
        for rows in product(slots,repeat=p):
            U=sum(u for u,c in rows); C=sum(c for u,c in rows)
            G=sum(c-u for u,c in rows)
            if C!=U+G:
                raise RuntimeError('R72 finite gain identity failed')
            gain+=1
            for r in range(C+3):
                if (r<=C)!=(max(0,r-U)<=G):
                    raise RuntimeError('R72 finite deficit equivalence failed')
                repair+=1
    if (balanced,gain,repair)!=(5992,3616,39088):
        raise RuntimeError(f'R72 regression coverage mismatch: {(balanced,gain,repair)}')
    print(f'[R72 PASS] {balanced:,} balanced finite sums; {gain:,} partition gain sums; {repair:,} deficit equivalences. Lean elaboration requires full gate.',flush=True)

def verify_palette_transversals():
    result=palette_transversal_run()
    expected=json.loads((ROOT/'results/R73.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R73 exact transversal ledger mismatch')
    print('[R73 PASS] '+json.dumps(result,sort_keys=True)+'; 243 previously audited Lean declarations retained; no new Lean promotion.',flush=True)

def verify_quintic_r74():
    result=quintic_r74_run()
    expected=json.loads((ROOT/'results/R74.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R74 exact incidence and Burnside ledger mismatch')
    c=result['cover'];r=result['partial'][0];b=result['burnside']
    print(f'[R74 PASS] {r["graphs"]:,} new configurations; {r["colorings"]:,} verified representative colorings; Burnside {b["fixed_sum"]:,}/{b["group"]}={b["orbits"]:,}; {c["partial_graphs"]:,}/{c["partial_total_graphs"]:,} partial profile; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r75():
    result=quintic_r75_run()
    expected=json.loads((ROOT/'results/R75.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R75 exact final incidence and Burnside ledger mismatch')
    c=result['cover']; rows=result['partial']; b=result['burnside']
    print(f'[R75 PASS] {sum(r["graphs"] for r in rows):,} new configurations; {sum(r["colorings"] for r in rows):,} verified representative colorings; Burnside counts {[(x["fixed_sum"],x["group"],x["orbits"]) for x in b]}; {c["partial_graphs"]:,}/{c["partial_total_graphs"]:,} completed profile; {c["covered"]}/{c["required"]} complete profiles; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r76():
    result=quintic_r76_run()
    expected=json.loads((ROOT/'results/R76.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R76 exact low-component coverage and Burnside ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R76 PASS] {c["r76_graphs"]:,} new configurations; {sum(x["row"]["colorings"] for x in rows):,} verified representative colorings; {sum(len(x["burnside"]) for x in rows)} independent Burnside counts; {c["r76_graphs"]:,}/{c["r76_total_graphs"]:,} new partial profile; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r77(workers=1):
    result=quintic_r77_run(workers=workers)
    expected=json.loads((ROOT/'results/R77.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R77 exact low-component coverage and Burnside ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R77 PASS] {c["r77_graphs"]:,} new configurations; {sum(x["row"]["colorings"] for x in rows):,} verified representative colorings; {sum(len(x["burnside"]) for x in rows)} independent Burnside counts; {c["r77_profile_graphs"]:,}/{c["r76_total_graphs"]:,} profile configurations; {c["covered"]}/{c["required"]} complete profiles; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r78():
    result=quintic_r78_run()
    expected=json.loads((ROOT/'results/R78.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R78 exact low-component coverage and Burnside ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R78 PASS] {c["r78_graphs"]:,} new configurations; {sum(x["row"]["colorings"] for x in rows):,} verified representative colorings; {sum(len(x["burnside"]) for x in rows)} independent Burnside counts; {c["r78_graphs"]:,}/{c["r78_total_graphs"]:,} profile configurations; {c["covered"]}/{c["required"]} complete profiles; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r79(workers=1):
    result=quintic_r79_run(workers=workers)
    expected=json.loads((ROOT/'results/R79.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R79 exact low-component coverage and Burnside ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R79 PASS] {c["r79_graphs"]:,} new configurations; {sum(x["row"]["colorings"] for x in rows):,} verified representative colorings; {sum(len(x["burnside"]) for x in rows)} independent Burnside counts; {c["r79_graphs"]:,}/{c["r79_total_graphs"]:,} partial profile configurations; {c["covered"]}/{c["required"]} complete profiles; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r80(workers=1):
    result=quintic_r80_run(workers=workers)
    expected=json.loads((ROOT/'results/R80.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R80 exact low-component coverage and Burnside ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R80 PASS] {c["r80_graphs"]:,} new configurations; {sum(x["row"]["colorings"] for x in rows):,} verified representative colorings; {sum(len(x["burnside"]) for x in rows)} independent Burnside counts; {c["r80_profile_graphs"]:,}/{c["r79_total_graphs"]:,} profile configurations; {c["covered"]}/{c["required"]} complete profiles; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r81(workers=1):
    result=quintic_r81_run(workers=workers)
    expected=json.loads((ROOT/'results/R81.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R81 exact low-component coverage and Burnside ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R81 PASS] {c["r81_graphs"]:,} new configurations; {sum(x["row"]["colorings"] for x in rows):,} verified representative colorings; {sum(len(x["burnside"]) for x in rows)} independent Burnside counts; {c["r81_profile_graphs"]:,}/{c["r79_total_graphs"]:,} profile configurations; {c["covered"]}/{c["required"]} complete profiles; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r82(workers=1):
    result=quintic_r82_run(workers=workers)
    expected=json.loads((ROOT/'results/R82.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R82 exact low-component coverage and Burnside ledger mismatch')
    c=result['cover'];rows=result['rows'];census=result['census']
    print(f'[R82 CENSUS PASS] {len(census)} low strata; {sum(x["graphs"] for x in census):,} enumerated configurations; {sum(x["graph_orbits"] for x in census):,} counted orbit representatives; {sum(x["incidence_orbits"] for x in census):,} independent Burnside counts. Census alone is not a colorability certificate.',flush=True)
    print(f'[R82 PASS] {c["r82_graphs"]:,} new configurations; {sum(x["row"]["colorings"] for x in rows):,} verified representative colorings; {sum(len(x["burnside"]) for x in rows)} independent Burnside counts; {c["r82_graphs"]:,}/{c["r82_total_graphs"]:,} partial profile configurations; {c["covered"]}/{c["required"]} complete profiles; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r83():
    result=quintic_r83_run()
    expected=json.loads((ROOT/'results/R83.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R83 matching and incidence-block ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R83 PASS] {c["r83_graphs"]:,} new configurations; {sum(x["colorings"] for x in rows):,} verified representative colorings; {len(rows)} independent Burnside blocks; {c["r83_profile_graphs"]:,}/{c["r82_total_graphs"]:,} partial profile configurations; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r84(workers=1):
    result=quintic_r84_run(workers=workers)
    expected=json.loads((ROOT/'results/R84.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R84 exact triangle closure ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R84 PASS] {c["r84_graphs"]:,} new configurations; {sum(x["colorings"] for x in rows):,} verified representative colorings; {len(rows)} independent Burnside blocks; {c["r84_blocks"]}/92 triangle blocks; {c["r84_profile_graphs"]:,}/{c["r82_total_graphs"]:,} profile configurations; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r85(workers=1):
    result=quintic_r85_run(workers=workers)
    expected=json.loads((ROOT/'results/R85.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R85 exact degree-four-edge ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R85 PASS] {c["r85_graphs"]:,} new configurations; {sum(x["colorings"] for x in rows):,} verified representative colorings; {len(rows)} independent Burnside blocks; {c["r85_blocks"]}/{c["r85_total_blocks"]} degree-four-edge blocks; {c["r85_profile_graphs"]:,}/{c["r82_total_graphs"]:,} profile configurations; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r86(workers=1):
    result=quintic_r86_run(workers=workers)
    expected=json.loads((ROOT/'results/R86.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R86 exact mixed-degree-edge ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R86 PASS] {c["r86_graphs"]:,} new configurations; {sum(x["colorings"] for x in rows):,} verified representative colorings; {len(rows)} independent Burnside blocks; {c["r86_blocks"]}/{c["r86_total_blocks"]} mixed-degree-edge blocks; {c["r86_profile_graphs"]:,}/{c["r82_total_graphs"]:,} profile configurations; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

def verify_quintic_r87(workers=1):
    result=quintic_r87_run(workers=workers)
    expected=json.loads((ROOT/'results/R87.json').read_text(encoding='utf-8'))
    if result!=expected:raise RuntimeError('R87 exact two-edge-path ledger mismatch')
    c=result['cover'];rows=result['rows']
    print(f'[R87 PASS] {c["r87_graphs"]:,} new configurations; {sum(x["colorings"] for x in rows):,} verified representative colorings; {len(rows)} independent Burnside blocks; {c["r87_blocks"]}/{c["r87_total_blocks"]} two-edge-path blocks; {c["r87_profile_graphs"]:,}/{c["r82_total_graphs"]:,} profile configurations; {c["graphs"]:,} cumulative configurations. Conditional on Vizing premises; 243 audited Lean declarations unchanged.',flush=True)

if __name__=='__main__': main()
