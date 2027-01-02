"""Small exhaustive checks for integer_four's cut-feasibility helper.

This validates the helper on tiny integer systems only; it is not a
certificate for any of the Hadamard edge exclusions.
"""
from itertools import combinations_with_replacement, product

from integer_four import integer


def run():
    vectors = list(product(range(2), repeat=2))
    single = 0
    for size in range(1, 4):
        for mask in range(1, 1 << len(vectors)):
            options = [list(v) for i, v in enumerate(vectors)
                       if mask >> i & 1]
            attainable = {
                tuple(map(sum, zip(*choice)))
                for choice in combinations_with_replacement(
                    [tuple(v) for v in options], size
                )
            }
            for target in product(range(size + 1), repeat=2):
                result = integer(list(target), [(size, options)], limit=20)
                assert (result == "yes") == (target in attainable)
                assert result not in ("limit", "slow")
                single += 1

    values = (0, 1, 2)
    sets = [[x for i, x in enumerate(values) if mask >> i & 1]
            for mask in range(1, 1 << len(values))]
    paired = 0
    for left in sets:
        for right in sets:
            attainable = {x + y for x in left for y in right}
            families = [
                (1, [[x] for x in left]),
                (1, [[x] for x in right]),
            ]
            for target in range(5):
                result = integer([target], families, limit=20)
                assert (result == "yes") == (target in attainable)
                assert result not in ("limit", "slow")
                paired += 1

    assert single == 435 and paired == 245
    print(single, "single-family and", paired,
          "two-family exact helper comparisons passed")


if __name__ == "__main__":
    run()
