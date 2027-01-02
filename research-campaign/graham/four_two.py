"""OpenAI Codex. Four holes and two vacant exits, local checks only."""
from collections import Counter
from itertools import product, combinations

def partitions(n):
    if not n:
        yield ()
    for i in range(1,n+1):
        for tail in partitions(n-i):
            if not tail or tail[0] <= i:
                yield (i,)+tail

def common(rows, n=3):
    return any(sum(g in r for r in rows)>=n for g in 'AB')

def check():
    assert __debug__
    count=Counter()
    # Group horizontal offers by relay. At most one spent spare.
    for n in range(1,6):
        for p in partitions(n):
            for loss in range(-1,len(p)):
                out=sum((k+(i!=loss))//2 for i,k in enumerate(p))
                assert out >= (n+(loss<0))//2
                count['relay']+=1
            for direct in range(6-n):
                got=direct+sum((k+1)//2 for k in p)
                if n+direct==5 or (n+direct==4 and direct):
                    assert (got+1)//2>=2
                    count['exit']+=1
    for p in range(1,6):
        for q in range(min(5-p,p)+1):
            k=5-p-q
            rows=['A']*p+['B']*q+['AB']*k
            m=p+q
            assert 5-q>=3
            count['profiles']+=1
            if m>=3 and p<5:
                donors=set(rows)
                suitable=set()
                for i,r in enumerate(rows):
                    left=rows[:i]+rows[i+1:]
                    if sum(len(s)==1 for s in left)>=3 and common(left,1) and all(
                        any(g in s for s in left) for g in 'AB'):
                        suitable.add(r)
                        assert any(any(g in s for g in r) for s in left)
                if m==3:
                    assert 'AB' in suitable and 5-q>=4
                elif p<4:
                    assert suitable==donors
                    if len(donors)<=2: assert k==0
                else:
                    assert 'A' in suitable
            if m>2:continue
            assert k>=3
            ab=rows.index('AB')
            rem=rows[:ab]+rows[ab+1:]
            assert common(rem)
            for g,h in ('AB','BA'):
                assert any(g in r and sum(h in s for s in rows[:i]+rows[i+1:])>=3
                           for i,r in enumerate(rows))
                hit=any(g in r and all(h in s for s in rem[:i]+rem[i+1:])
                        for i,r in enumerate(rem))
                if not hit: assert p==2 and q==0 and g=='A'
                # Prefix starting at g plus one singleton via W.
                assert any(g in rows[i] and len(rows[j])==1 and common(
                    [r for t,r in enumerate(rows) if t not in (i,j)])
                    for i,j in product(range(5),repeat=2) if i!=j)
                count['endpoint']+=1
            assert any(len(r)==1 and common(rem[:i]+rem[i+1:]) for i,r in enumerate(rem))
    # Base losses and simultaneous W transfers with one possible T hole.
    for l,r in product(range(1,4),repeat=2):
        if l+r<=3: assert min(l,r)==1
    for w,y,c,x in product(range(2),repeat=4):
        if w+y+c+x<3:continue
        if not y:
            assert ((w+(3+1)//2+(x+1)//2)//2)//2+c>=2
        elif not c:
            assert (((3+1)//2//2+1)//2)+(((x+1)//2+w)//2+y)//2>=2
        else:
            assert (((3+1)//2+w)//2+y)//2+c>=2
        count['vertical']+=1
    # Five A donors, distinct labels for three base tokens.
    for chosen in combinations(range(5),3):
        unused=5-len(chosen)
        assert unused==2 and (unused-1+1)//2+(1+1)//2>=2
        assert ((5-unused+1)//2//2+1)//2>=1
        count['base']+=1
    print(count)

if __name__=='__main__':
    check()
