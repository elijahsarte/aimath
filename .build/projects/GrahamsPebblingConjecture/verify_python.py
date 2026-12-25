"""Standalone exact certificate gate for the repository or a prepared Lake workspace."""

import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / ".build" / "aimath_verification.py").is_file())
SOURCES = HERE if (HERE / "Pebbling.lean").is_file() else REPO / "GrahamsPebblingConjecture"
sys.path.insert(0, str(REPO / ".build"))
from aimath_verification import Cache


def verify_all(accelerate_cuts=False):
    from dyadic_checks import verify_dyadic
    verify_dyadic()
    from height_cuts import verify_height_cuts
    verify_height_cuts()
    from balanced_large_targets import verify_balanced_large_targets
    from eleven_cut_targets import verify_eleven_cut_targets
    from eight_checks import verify_eight
    from factor_transfer_checks import verify_factor_transfer
    from fifteen_cut_exceptions import verify_fifteen_exceptions, verify_sixteen_large_exceptions
    from floor_covers import verify_floor_covers
    from heavy_box_frontier import verify_heavy_box_large_targets
    from midpoint_search import verify_midpoint_support
    from near_balanced_checks import verify_near_balanced
    from nine_cut_checks import verify_square_nine
    from nine_checks import verify_nine
    from paired_covers import verify_partition_covers
    from rooted_capped_covers import verify_rooted_capped_covers
    from potential_checks import verify_potential
    from path_spectrum import verify_path_spectrum
    from seven_cut_checks import verify_original_square_seven
    from square_cut_search import verify_square_eight
    from square_paths import verify_square_paths
    from six_cut_checks import verify_six_cuts
    from support_checks import verify_support
    from ten_cut_checks import verify_square_ten_targets
    from twelve_cut_targets import verify_twelve_cut_targets
    from wide_cut_frontier import verify_large_targets

    verify_eight()
    verify_nine()
    verify_support()
    verify_six_cuts()
    verify_original_square_seven()
    verify_square_eight()
    verify_square_nine()
    if accelerate_cuts:
        from ten_cut_accelerated import verify_low_boundary_targets
        verify_square_ten_targets(6)
        verify_low_boundary_targets()
    else:
        verify_square_ten_targets(4)
    for deletions in (11, 12, 13):
        verify_large_targets(deletions)
    verify_eleven_cut_targets()
    verify_twelve_cut_targets()
    verify_heavy_box_large_targets(14)
    verify_heavy_box_large_targets(15)
    verify_fifteen_exceptions()
    verify_heavy_box_large_targets(16)
    verify_sixteen_large_exceptions()
    verify_near_balanced()
    verify_balanced_large_targets(18)
    verify_balanced_large_targets(19)
    verify_factor_transfer()
    verify_path_spectrum()
    verify_square_paths(5)
    verify_square_paths(6)
    verify_square_paths(7)
    verify_square_paths(8)
    verify_midpoint_support(9)
    verify_midpoint_support(10)
    verify_midpoint_support(11)
    verify_floor_covers()
    verify_partition_covers()
    verify_rooted_capped_covers()
    verify_potential()
    from column_heights import verify_columns
    from column_witness import verify_witnesses
    from antipode_trees import verify_antipodes
    verify_columns()
    verify_witnesses()
    verify_antipodes()


if __name__ == "__main__":
    verify_all()
