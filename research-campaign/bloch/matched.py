"""Verify shifted samples above the new conditional angular minimum."""
from sample_center import samples, valid, constants, Q, s, reprice
from angle_cover import RAISED


def shifted():
    assert __debug__ and RAISED==Q('.44860164')
    assert s.C0==(Q(0),Q('.151'))
    rows=samples()
    limits=[constants(i) for i in range(len(rows))]
    offset=Q('.0528665')
    target=Q('.4486006')
    assert len(rows)==256 and valid(reprice(rows,offset),limits,target,RAISED)
    print('shifted radius',target,'center',s.C0[1]-offset)
    return target


if __name__=='__main__':
    shifted()
