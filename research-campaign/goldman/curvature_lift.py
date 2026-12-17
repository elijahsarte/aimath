"""OpenAI Codex. Turning and polynomial-model obstruction identities."""
from fractions import Fraction as Q
from itertools import product


def crossings(turns):
    # Angles in half-turns. At each level j+1/3 count both senses.
    w=0
    counts=[0,0,0]
    reverse=[0,0,0]
    for t in turns:
        low,high=sorted((w,w+t))
        for level in range(low,high):
            counts[level%3]+=1
            reverse[level%3]+=int(t<0)
        w+=t
    if w<=0 or w%6:
        return 0
    assert sum(counts)==sum(map(abs,turns))
    assert all(n==w//3+2*a for n,a in zip(counts,reverse))
    assert any(3*n<=sum(counts) for n in counts)
    return 1


def obstruction(p,a):
    assert 1<(p+1)*a<p
    powers=[0]
    for j in range(1,p+1):
        # Monic polynomial coefficient [z^(p+1-j)] is zero below j=p.
        powers.append(-j*(1/a if j==p else 0))
    assert abs(powers[p])>p+1
    for x,y in [(Q(-2),Q(1,2)),(Q(-1,3),Q(5,4)),(Q(7,6),Q(0))]:
        assert x*x+y*y>1
        assert 1+p*(x*x+y*y+x)/((x+1)**2+y*y)>0


if __name__=='__main__':
    assert __debug__
    n=sum(crossings(ts) for ts in product(range(-4,5),repeat=5))
    tests=0
    for p in range(2,201):
        for i in range(1,10):
            obstruction(p,Q(10+i*(p-1),10*(p+1)))
            tests+=1
    print(n,'crossing systems and',tests,'obstruction checks passed')
