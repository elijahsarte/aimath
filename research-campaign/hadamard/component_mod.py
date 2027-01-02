"""OpenAI Codex. A sparse modular test of singularity via connected components."""

from functools import lru_cache

from component_gram import components


@lru_cache(maxsize=8192)
def invariants(component, p):
    n = len(component)
    matrix = [[(24 * (i == j) + 4 * (j in adjacent)) % p for j in range(i+1)]
              for i, (_, adjacent) in enumerate(component)]
    ones = [1] * n
    r = [v % p for v, _ in component]
    alpha = beta = gamma = 0
    for i in range(n):
        diagonal = matrix[i][i]
        if not diagonal:
            return None
        inverse = pow(diagonal, -1, p)
        alpha += inverse * ones[i] * ones[i]
        beta += inverse * ones[i] * r[i]
        gamma += inverse * r[i] * r[i]
        for j in range(i+1,n):
            factor = matrix[j][i] * inverse % p
            if not factor:
                continue
            ones[j] = (ones[j] - factor * ones[i]) % p
            r[j] = (r[j] - factor * r[i]) % p
            for k in range(i+1,j+1):
                matrix[j][k] = (matrix[j][k] - factor * matrix[k][i]) % p
    return alpha % p, beta % p, gamma % p


def root_possible(graph, row_sums, p=1009):
    """Return False only when the root Gram modification is nonsingular."""
    if len(graph) % p == 0:
        return True
    alpha = beta = gamma = 0
    for component in components(graph, row_sums):
        values = invariants(component, p)
        if values is None:
            return True
        a,b,c = values
        alpha += a
        beta += b
        gamma += c
    return ((1-alpha)*(len(graph)-gamma)-beta**2) % p == 0


def full_singular(graph, row_sums, p):
    n = len(graph)
    matrix = [[(n * (24*(i == j)-1+4*(j in graph[i]))-x*y) % p
               for j,y in enumerate(row_sums)] for i,x in enumerate(row_sums)]
    for i in range(n):
        pivot = next((j for j in range(i,n) if matrix[j][i]), None)
        if pivot is None:
            return True
        matrix[pivot],matrix[i] = matrix[i],matrix[pivot]
        inv = pow(matrix[i][i],-1,p)
        for j in range(i+1,n):
            factor = matrix[j][i]*inv % p
            for k in range(i+1,n):
                matrix[j][k] = (matrix[j][k]-factor*matrix[i][k]) % p
    return False


def check():
    from itertools import combinations

    n = 5
    edges = list(combinations(range(n), 2))
    r = [3, -1, 3, 7, -5]
    checked = inconclusive = 0
    for mask in range(1 << len(edges)):
        graph = [[] for _ in r]
        for i, (a,b) in enumerate(edges):
            if mask >> i & 1:
                graph[a].append(b)
                graph[b].append(a)
        for p in (5,7,11,1009):
            expected = full_singular(graph,r,p)
            flag = root_possible(graph,r,p)
            assert not expected or flag
            if n % p and all(invariants(component,p) is not None
                             for component in components(graph,r)):
                assert expected == flag
            else:
                inconclusive += 1
            checked += 1
    return checked, inconclusive


if __name__ == "__main__":
    print(check())
