"""OpenAI Codex. Integrate a nonconstant support along the limiting arcs."""
from inverse_edge_monotone import Q,prepared,sharpen
from unequal_affine_center import interval_passes
from mirrored_shift import THRESHOLD

SPECIAL=(6,7,14,23)


def lower_width(p,i):
    q,t=p[i][0]
    r,s=p[(i+1)%24][0]
    assert q==r or ((q+1)%4==r and s==0)
    v=s if q==r else Q(1)
    x=(v-t)/(1+v*t)
    assert 0<x<1
    return 2*(x-x**3/3+x**5/5-x**7/7)


def params(p,l,i):
    c,w,y=l[i]
    z=l[(i+1)%24][2]
    a=lower_width(p,i)
    assert 0<a<w<1
    if i<10:
        assert max(y,z)==1 and min(y,z)>0
        k=2
        m=Q('3.48')*(1-w*w/12)/2
    else:
        assert max(y,z)==0 and min(y,z)<0
        k=1
        m=Q('.86')*(1-w*w/6)
    return c,w,a,k,m*(1-w*w/6),y<z


def cost(d,c,w,a,k,m,low,v):
    if not low:
        integral=d**(k+2)/(k+2)
    elif k==1:
        integral=a*d*d/2-d**3/3
    else:
        integral=a*a*d*d/2-2*a*d**3/3+d**4/4
    return (c-v)*(d*d/2-d**4/24+d**6/720)-m*integral


LEVEL=Q('.4516837196')
OFFSET=Q('.017827712459')


def check():
    assert __debug__
    p,old=prepared()
    l=sharpen(old)
    assert len(p)==len(l)==24
    assert all(c>LEVEL and 0<w<1 for c,w,_ in l)
    for i in range(24):
        if i not in SPECIAL:
            assert interval_passes(p,l,i,LEVEL,OFFSET)
            continue
        c,w,a,k,m,first_low=params(p,l,i)
        assert (c-LEVEL)*(1-w*w/6)>m*w**k
        lo,hi=(map(Q,('.037695475737','.043560599685')) if k==2 else
               map(Q,('.030223757427','.138863762522')))
        assert 0<min(lo,hi)<=max(lo,hi)<a and lo+hi>w
        for j,low in ((i,first_low),((i+1)%24,not first_low)):
            x=max(v-u*(LEVEL-THRESHOLD) for v,u in p[j][1])+OFFSET*l[j][2]
            gap=x-LEVEL-cost(lo if low else hi,c,w,a,k,m,low,LEVEL)
            assert gap>0
            print(i,low,float(gap),flush=True)
        assert not interval_passes(p,l,i,LEVEL,OFFSET)
    print('integral',LEVEL,OFFSET,flush=True)


if __name__=='__main__':
    check()
