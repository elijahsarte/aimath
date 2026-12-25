"""Check the remaining internal extensions for the first tree factor."""
from finite_checks import LEMKE, adjacency, solver
from star_prism import CASES


def verify():
    count = 0
    for (i,r),(_,core) in CASES.items():
        graph = adjacency(8,((u-1,v-1) for u,v in LEMKE[i]))
        two = solver(graph,r,2)
        for x in range(8):
            if not two(tuple(v+int(x==j) for j,v in enumerate(core))):
                raise ValueError((i,r,x))
            count += 1
        two.cache_clear()
    if count!=32:
        raise ValueError(count)
    print('Verified',count,'internal extensions')


if __name__=='__main__':
    verify()
