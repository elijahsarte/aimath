"""R13 exact independent tests of generated certificate table and stronger bound."""
from fractions import Fraction as Q
from math import prod, isqrt
import re, json

def verify(root,bareiss,dot,rng):
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    def parts(fuel,n,lo):
        if n==0: return [()]
        if fuel==0: return []
        return [(k,)+p for k in range(lo,n+1) for p in parts(fuel-1,n-k,k)]
    P=parts(23,23,1)
    ck(len(P)==1255 and len(set(P))==1255)
    rows=[]
    for file in sorted((root/'Hadamard/Certificates/PartitionSieve').glob('Chunk*.lean')):
        rows.extend((tuple(map(int,p.split(', '))),int(r)) for p,r in re.findall(r'\(\[([0-9, ]+)\], ([0-9]+)\)',file.read_text(encoding='utf-8')))
    ck([p for p,r in rows]==P)
    ex={tuple(r['partition']) for r in json.loads((root/'data/order23_template_moments.json').read_text())}
    base=2**22; record=662671875; found=set()
    for p,r in rows:
        val=Q(20)**(23-len(p))*prod(20+4*k for k in p)*(1-sum(Q(k,20+4*k) for k in p))
        ck(sum(p)==23 and min(p)>=1 and tuple(sorted(p))==p)
        ck((base*r)**2<=val<(base*(r+1))**2)
        ck(val<=(base*record)**2 or (base*r)**2<val<(base*(r+1))**2 or p in ex)
        if val>(base*record)**2 and val==(base*r)**2: found.add(p)
    ck(found==ex)
    # Independent exhaustive dynamic programming for all admissible scalar columns in low branch.
    vals=[x for x in range(-23,24) if x%4==3]
    states={(0,0)}
    for _ in range(22):
        states={(s+x,e+x*x) for s,e in states for x in vals if e+x*x<=53}
    for s,e in states:
        ck((23+s)%4==1);ck(23+s<=13);ck(e%8==6)
    m=92; t=299; cap=22*23**3-23*54
    num=(m*m*529+(2*m+23)*t)**23; den=23**23*(m**22*(m+23))**2*base**2
    lo=isqrt(num//den); hi=isqrt(23**3*cap**22//(22**22*23**46*base**2))
    ck(lo==1020624619);ck(hi==1035123970);ck(cap==266432);ck(lo<hi<1039062520)
    ck(hi*base==4341624607866880)
    print(f'R13: scalar lattice classification {len(P)} partitions, {len(found)} above-record square-compatible; audited in R13')
    print(f'R13 strengthened energy target: {hi*base}; normalized {hi} (certified by R13 host build)')
    return count
