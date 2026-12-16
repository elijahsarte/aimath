"""Dual isolate images when there are 19 edges and one vertex of degree four."""
from itertools import combinations, combinations_with_replacement as comb
from functools import lru_cache

@lru_cache(None)
def group(v,b,k):
    typ=[(v,b,l,x,8-6*v-2*b+2*l+x) for l in range(min(b,4)+1) for x in (-1,1) if abs(8-6*v-2*b+2*l+x)<=7]
    out=[]
    for z in comb(typ,k):
        if sum(i[2] for i in z)>8:continue
        if sum(i[4]**2 for i in z)>119:continue
        out.append(z)
    return out

def trials(e,a):
    for T in group(0,3,4):
        if sum(i[2] for i in T)!=4 or sum(i[3] for i in T)!=-2:continue
        for L in group(1,4,e-8):
            for D in group(1,2,11-2*(e-9)):
                if sum(i[2] for i in L+D)!=8:continue
                if sum(i[1]*i[3] for i in T+L+D)!=4*a:continue
                for I in group(1,0,e-2):
                    z=T+L+D+I
                    if sum(i[3] for i in z)!=3:continue
                    if sum(i[4]**2 for i in z)!=119:continue
                    if sum(i[4]*i[3] for i in z)!=-7:continue
                    if sum(i[4]*i[1] for i in z)!=28:continue
                    if sum(i[4]*i[2] for i in z)!=28:continue
                    yield z
def check(z):
    for i,(v,b,l,x,s) in enumerate(z):
        if not b:continue
        if not any(sum(z[j][4] for j in N)==7*(1-v) and sum(j<4 for j in N)==l for N in combinations([j for j,r in enumerate(z) if j!=i and r[1]],b)):
            return False
    return True
if __name__=='__main__':
    for e in [8,9,10]:
        for a in range(5):
            z=[w for w in trials(e,a) if check(w)]
            print(e,a,len(z))
            assert not z
