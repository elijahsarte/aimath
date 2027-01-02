"""OpenAI Codex. Factor the Gram determinant test by graph component."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from shape_four import solve


def components(edges, row_sums):
    unseen = set(range(len(edges)))
    while unseen:
        seed = min(unseen)
        todo = [seed]
        unseen.remove(seed)
        for i in todo:
            for j in edges[i]:
                if j in unseen:
                    unseen.remove(j)
                    todo.append(j)
        order = sorted(todo)
        local = {i: j for j, i in enumerate(order)}
        yield tuple((row_sums[i], tuple(sorted(local[j] for j in edges[i])))
                    for i in order)


@lru_cache(maxsize=8192)
def component_data(component):
    r = [v for v, _ in component]
    order = len(r)
    matrix = [[24 * (i == j) + 4 * (j in nbrs) for j in range(order)]
              for i, (_, nbrs) in enumerate(component)]
    one_image, determinant = solve(matrix, [1] * order)
    row_image, second_determinant = solve(matrix, r)
    assert determinant == second_determinant
    alpha = Fraction(sum(one_image), determinant)
    beta = Fraction(sum(row_image), determinant)
    gamma = Fraction(sum(x*y for x, y in zip(r, row_image)), determinant)
    return alpha, beta, gamma, determinant


def root_record(edges, row_sums):
    alpha = beta = gamma = 0
    determinant = 1
    for component in components(edges, row_sums):
        a, b, c, d = component_data(component)
        alpha += a
        beta += b
        gamma += c
        determinant *= d
    gram_determinant = (1 - alpha) * determinant
    assert gram_determinant.denominator == 1 and gram_determinant > 0
    inverse_root = gamma + beta**2 / (1 - alpha)
    return inverse_root, gram_determinant.numerator


def check():
    n = 5
    potential = list(combinations(range(n), 2))
    r = [3, -1, 3, 7, -5]
    tested = 0
    for bits in range(1 << len(potential)):
        edges = [[] for _ in r]
        for k, (i, j) in enumerate(potential):
            if bits >> k & 1:
                edges[i].append(j)
                edges[j].append(i)
        gram = [[24 * (i == j) - 1 + 4 * (j in edges[i]) for j in range(n)]
                for i in range(n)]
        x, det = solve(gram, r)
        assert root_record(edges, r) == (Fraction(sum(a*b for a,b in zip(x,r)), det), det)
        tested += 1
    assert tested == 1024
    return tested


if __name__ == "__main__":
    print(check())
