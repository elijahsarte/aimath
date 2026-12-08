"""Export a bound on the occupied component containing an ordinary factor line."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from fiber_projection_cnf import Formula
from six_cut_checks import sites
from square_cut_search import square_geometry
from support_checks import COLUMNS, ROWS, flood


def line_sites(mask):
    return tuple(bit.bit_length() - 1 for bit in sites(mask))


def build_formula(deletions, maximum_order, *, one_line=False):
    if not 16 <= deletions <= 21 or not 0 <= maximum_order < 64 - deletions:
        raise ValueError("Invalid hole count or component size")
    factor, square = square_geometry()
    formula = Formula()
    holes = tuple(formula.new() for _ in range(64))
    core = tuple(formula.new() for _ in range(64))
    formula.count(holes, deletions)
    for mask in ROWS + COLUMNS:
        formula.at_most(tuple(-holes[v] for v in line_sites(mask)), 6)

    for v, neighbors in square.items():
        v_index = v.bit_length() - 1
        formula.add(-core[v_index], -holes[v_index])
        for u in line_sites(neighbors):
            formula.add(-core[v_index], holes[u], core[u])

    factor_masks = {1 << v: sum(1 << u for u in row) for v, row in enumerate(factor)}
    lines = ROWS[2:] if one_line else ROWS[2:] + COLUMNS[2:]
    selected = tuple(formula.new() for _ in lines) if one_line else (None,) * len(lines)
    if one_line:
        formula.add(*selected)
    for line, choose in zip(lines, selected, strict=True):
        coords = line_sites(line)
        guard = (-choose,) if choose is not None else ()
        if choose is not None:
            for triple in combinations(coords, 3):
                formula.add(-choose, *(-holes[v] for v in triple))
        for a, b in combinations(range(8), 2):
            surviving = 255 ^ ((1 << a) | (1 << b))
            star = surviving & 0b10111000
            principal = flood(star & -star, surviving, factor_masks)
            absent = tuple(-holes[v] if i in (a, b) else holes[v] for i, v in enumerate(coords))
            for v in line_sites(principal):
                formula.add(*guard, *absent, core[coords[v]])
    formula.at_most(core, maximum_order)
    return formula


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("deletions", type=int)
    parser.add_argument("maximum_order", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--one-line", action="store_true")
    args = parser.parse_args()
    formula = build_formula(args.deletions, args.maximum_order, one_line=args.one_line)
    formula.write(args.output)
    print(f"Wrote {formula.variables} variables and {len(formula.clauses)} clauses to {args.output}.")
