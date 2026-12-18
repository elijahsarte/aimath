"""OpenAI Codex. Independent projected PSD regression controls."""
from corner_gram import matrix,psd,both,groups
from itertools import product,permutations,combinations
from math import prod

def direct(M):
    for size in range(1,len(M)+1):
        for S in combinations(range(len(M)),size):
            det=sum((-1)**sum(a>b for a,b in combinations(p,2))*prod(M[i][j]for i,j in zip(S,p))
                    for p in permutations(S))
            if det<0:return False
    return True

def run():
    controls=0
    for a,b,c,d,e,f in product(range(-1,3),repeat=6):
        M=[[a,b,c],[b,d,e],[c,e,f]]
        assert direct(M)==psd(M)
        controls+=1
    tested=set()
    for i,exc,o,dual,graphs,leaf,labels,row in groups():
        for w in dual:
            for A in graphs:
                if (exc,o,w,A) in tested:continue
                tested.add((exc,o,w,A))
                c=w[0]
                chunks=both(exc,o,w,A)
                if not chunks:continue
                for X,cols,B,rows in (chunks[0],chunks[-1]):
                    T=matrix(exc,c,X,B)
                    for a,d in enumerate((1,3)):
                        for j,(s,_) in enumerate(c):
                            assert T[a+5][j]==sum(s*(2*(x>>j&1)-1)for x in rows if 2*x.bit_count()-3==d)
    print('PASS',controls,len(tested))

if __name__=='__main__':run()
