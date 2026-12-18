"""OpenAI Codex. Tight offset bracket on the shifted 24-arc certificate."""
from inverse_renew import Q,prepared,test
from unequal_affine_center import interval_passes

FLOOR=Q('.451618289')
CEILING=Q('.451618290')
OFFSET=Q('.017493088')


def check():
    assert __debug__
    p,l=prepared()
    assert len(p)==len(l)==24 and all(c>CEILING and 0<w<1 for c,w,y in l)
    assert all(m>=0 for k,row in p for v,m in row)
    assert test(p,l,FLOOR,FLOOR,OFFSET)
    assert not test(p,l,FLOOR,FLOOR,Q('.018'))
    for i,sign in ((6,1),(14,-1)):
        assert all(sign*l[j][2]>=0 for j in (i,i+1))
        assert not interval_passes(p,l,i,CEILING,OFFSET)
        print('limiting arc',i,sign,flush=True)
    print('shifted',FLOOR,OFFSET,flush=True)


if __name__=='__main__':
    check()
