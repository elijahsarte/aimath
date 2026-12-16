"""The shifted branch reaches the full chosen antipodal threshold."""
from matched import samples, valid, constants, Q, s, reprice, RAISED


def ceiling():
    assert __debug__ and RAISED==Q('.44860164')
    assert s.C0==(Q(0),Q('.151'))
    rows=samples()
    limits=[constants(i) for i in range(len(rows))]
    offset=Q('.0528665')
    assert len(rows)==256 and valid(reprice(rows,offset),limits,RAISED,RAISED)
    print('target and premise',RAISED,'center',s.C0[1]-offset)
    return RAISED


if __name__=='__main__':
    ceiling()
