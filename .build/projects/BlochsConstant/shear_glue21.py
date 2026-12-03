"""Check the local three-axis edge compatibility and closed face cycles."""
from itertools import product,combinations
from three_shear15 import S,I,SS,T,ROT,det
from fan18 import av
import json

def matrix(signs):return [[I[i][k]+T*sum(s*M[i][k] for s,M in zip(signs,SS)) for k in range(2)] for i in range(2)]
def zero(v):return all(x.sign()==0 for x in v)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def check():
    assert __debug__
    signs=list(product((-1,0,1),repeat=3));ms={s:matrix(s) for s in signs};count=0;bad=0
    for k,e in enumerate(ROT):
        assert zero(av(SS[k],e))
        for p,q in combinations(signs,2):
            matches=zero(sub(av(ms[p],e),av(ms[q],e)))
            if all(p[j]==q[j] for j in range(3) if j!=k):assert matches;count+=1
            elif not matches:bad+=1
    # The reference triangle with vertices 0,1,exp(i*pi/3).
    a=(S(0),S(0));b=(S(1),S(0));c=(-ROT[2][0],-ROT[2][1])
    for A in ms.values():
        assert det(A).sign()>0
        assert zero(add(add(av(A,sub(b,a)),av(A,sub(c,b))),av(A,sub(a,c))))
    assert count==81
    return {'edge_compatibility_cases':count,'closed_face_cycles':len(ms),'incompatible_other_sign_pairs':bad}
if __name__=='__main__':print(json.dumps(check(),indent=2))
