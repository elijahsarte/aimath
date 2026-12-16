"""Replay and pin the grouped mixed-core reverse census."""
from mixed import bounds
from mixed_reverse import verify

if __name__=='__main__':
    bounds()
    counts,squares=verify()
    assert counts=={0:1678,1:5196,2:1605,3:26}
    assert sorted(squares)==[(0,664062500,30),(1,663468750,0),(1,663468750,0)]
    print('Mixed-core reverse representatives',sum(counts.values()),'all excluded')
