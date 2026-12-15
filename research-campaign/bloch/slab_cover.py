"""Direct geometric proof of coverage without recursively regenerating every old subdivision."""
from hybrid import Q, read
from replay_radius47 import parse_cells, redundant, verify_partition, closed_sweep, area


def direct():
    assert __debug__
    data = read('radius_cover47_data.json')
    assert data['radius'] == '59/100' and not data['uncovered']
    original = parse_cells(data['certified'])
    delta = read('radius_delta50.json')
    parents, children = parse_cells(delta['parents']), parse_cells(delta['children'])
    assert set(parents)<=set(original)
    verify_partition(parents,children,[])
    cells = sorted((set(original)-set(parents))|set(children))
    assert len(cells)==len(original)-len(parents)+len(children)==1512
    xs = sorted({Q(0),Q(3,5)}|{x for a,b,c,d in cells for x in (a,b)})
    omitted = []
    for a,b in zip(xs,xs[1:]):
        active=sorted((c,d) for l,r,c,d in cells if l<=a and b<=r)
        end=Q(0)
        for c,d in active+[(Q(1),Q(1))]:
            assert c>=end
            if c>end:
                gap=(a,b,end,c)
                assert redundant(gap),gap
                omitted.append(gap)
            end=d
    assert area(cells+omitted)==Q(3,5)
    assert closed_sweep(cells+omitted)==len(xs)-1
    return cells, omitted, len(xs)-1


if __name__ == '__main__':
    cells, omitted, slabs = direct()
    print(len(cells),len(omitted),slabs)
