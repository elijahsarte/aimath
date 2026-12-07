"""Python-only certificate gate for the repository or a prepared Lake workspace."""

import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / ".build" / "aimath_verification.py").is_file())
SOURCES = HERE if (HERE / "Pebbling.lean").is_file() else REPO / "GrahamsPebblingConjecture"
sys.path.insert(0, str(REPO / ".build"))
from aimath_verification import Cache


def verify_all():
    from eight_checks import verify_eight
    from nine_checks import verify_nine
    from potential_checks import verify_potential
    from seven_cut_checks import verify_original_square_seven
    from six_cut_checks import verify_six_cuts
    from support_checks import verify_support

    verify_eight()
    verify_nine()
    verify_support()
    verify_six_cuts()
    verify_original_square_seven()
    verify_potential()


if __name__ == "__main__":
    verify_all()
