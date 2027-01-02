"""OpenAI Codex. Enumerate the permutation action forced by star_budget.md."""
from math import factorial


def reach(ordinary, exceptional, leaves):
    # Positions on u consist of ordinary + exceptional (excluding double labels).
    center = ordinary + exceptional
    start = tuple(range(center + leaves))
    seen = {start}
    todo = [start]
    while todo:
        state = todo.pop()
        for e in range(center):
            if state[e] < ordinary or state[e] >= center:
                continue
            for g in range(center):
                if ordinary <= state[g] < center:
                    continue
                for f in range(center, len(state)):
                    a = list(state)
                    a[e],a[g],a[f] = state[f],state[e],state[g]
                    after = tuple(a)
                    if after not in seen:
                        seen.add(after)
                        todo.append(after)
    return seen


if __name__ == '__main__':
    for u,j,v in [(2,1,2),(2,2,2),(3,1,2),(3,2,2),(2,1,3),(2,2,3)]:
        orbit=reach(u,j,v)
        expected = factorial(u+j)*factorial(u+v)//(2*factorial(u))
        assert len(orbit)==expected
        for a in orbit:
            assert all(x<u or x>=u+j for x in a[u+j:])
            assert sum(x>y for i,x in enumerate(a) for y in a[i+1:])%2==0
        print(u,j,v,len(orbit))
