"""Cyclic normal block of a putative 22-edge binary Gram."""
from itertools import combinations
def corr(a,b):
    return tuple(sum(v*b[(i+j)%11] for i,v in enumerate(a)) for j in range(11))
def check():
    signs=[tuple(-1 if i in z else 1 for i in range(11))
           for z in combinations(range(11),5)]
    ac={a:corr(a,a) for a in signs}
    counts=[0]*4
    for q in signs:
        for p in signs:
            counts[0]+=1
            t=tuple(v+q[(i+1)%11]+q[i-1] for i,v in enumerate(p))
            if max(map(abs,t))>1:continue
            counts[1]+=1
            if any(a+b!=-2 for a,b in zip(ac[p][1:],ac[q][1:])):continue
            counts[2]+=1
            if any(a+b!=4*(i==0) for i,(a,b) in enumerate(zip(corr(p,q),corr(q,t)))):continue
            counts[3]+=1
    assert counts[-1]==0
    print(counts)
if __name__=='__main__':check()
