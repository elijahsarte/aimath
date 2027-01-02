"""R15: exact relabeling, local defect and single-pair perturbation tests."""
from fractions import Fraction as Q
from math import prod,isqrt
from itertools import product
from collections import Counter
import re,json

def verify(root,bareiss,dot,rng):
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    parts=[]
    for file in sorted((root/'Hadamard/Certificates/PartitionSieve').glob('Chunk*.lean')):
        parts.extend(tuple(map(int,p.split(', '))) for p in re.findall(r'\(\[([0-9, ]+)\], [0-9]+\)',file.read_text(encoding='utf-8')))
    ck(len(parts)==1255)
    base=2**22; record=662671875
    cases=above=square=0; maxroot=0; survivors=[]
    for p in parts:
        perm=list(range(len(p)));rng.shuffle(perm)
        labels=[perm[k] for k,n in enumerate(p) for _ in range(n)];rng.shuffle(labels)
        c=Counter(labels);order=sorted(c,key=lambda k:(c[k],k));relabel={k:i for i,k in enumerate(order)}
        new=[relabel[x] for x in labels]
        ck(tuple(Counter(new)[k] for k in range(len(p)))==p)
        ck(all((labels[i]==labels[j])==(new[i]==new[j]) for i in range(23) for j in range(23)))
        d=[20+4*k for k in p];w=1-sum(Q(k,t) for k,t in zip(p,d))
        det=Q(20)**(23-len(p))*prod(d)*w
        diag=[Q(1,20)-Q(1,5*t)+1/(t*t*w) for t in d]
        for a in range(len(p)):
            for b in range(a,len(p)):
                if a==b and p[a]<2: continue
                old=3 if a==b else -1
                inv=-(Q(1,5*d[a]) if a==b else 0)+1/(d[a]*d[b]*w)
                # Changing a single symmetric pair to another parity-compatible value.
                for value in range(-21,24,4):
                    if value==old:continue
                    delta=value-old
                    dd=det*((1+delta*inv)**2-delta**2*diag[a]*diag[b])
                    ck(dd.denominator==1);cases+=1
                    if dd<= (base*record)**2:continue
                    above+=1
                    q=dd/(base**2)
                    if q.denominator==1:
                        r=isqrt(q.numerator)
                        if r*r==q.numerator:
                            square+=1;maxroot=max(maxroot,r)
                            survivors.append({'partition':list(p),'blocks':[a,b],'old':old,'new':value,'normalized_root':r})
        # independent direct determinant on one representative modified pair per partition
        lab=[k for k,n in enumerate(p) for _ in range(n)]
        a,b=lab[0],lab[1]; old=3 if a==b else -1; delta=4
        G=[[23 if i==j else 3 if lab[i]==lab[j] else -1 for j in range(23)] for i in range(23)]
        G[0][1]+=delta;G[1][0]+=delta
        inv=-(Q(1,5*d[a]) if a==b else 0)+1/(d[a]*d[b]*w)
        ck(bareiss(G)==det*((1+delta*inv)**2-delta**2*diag[a]*diag[b]))
    for n in range(3,64,4):ck(bareiss([[n,3,-1],[3,n,3],[-1,3,n]])==n**3-19*n-18)
    for a,b,c in product(range(-21,24,4),repeat=3):
        if a not in (-1,3):ck(23**3-23*(a*a+b*b+c*c)+2*a*b*c<=11592)
    expected=json.loads((root/'data/r15_single_pair.json').read_text())
    result={'cases':cases,'above_record':above,'square_compatible':square,'max_normalized_root':maxroot,'survivors':survivors}
    ck(result==expected)
    print(f'R15: single-pair perturbation cases {cases}; above record {above}; lattice square-compatible {square}; maximum normalized square root {maxroot}; exact Python only')
    return count
