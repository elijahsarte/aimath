"""Exact R14 checks; not Lean certification."""
from fractions import Fraction as Q
from math import prod,isqrt
import re,json
from collections import Counter

def verify(root,bareiss,dot,rng):
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    rows=[]
    for file in sorted((root/'Hadamard/Certificates/PartitionSieve').glob('Chunk*.lean')):
        rows.extend(tuple(map(int,p.split(', '))) for p in re.findall(r'\(\[([0-9, ]+)\], [0-9]+\)',file.read_text(encoding='utf-8')))
    ck(len(rows)==len(set(rows))==1255)
    for p in rows:
        labels=[k for k,n in enumerate(p) for _ in range(n)]
        # Permute the labels to make the regression independent of contiguous blocks.
        rng.shuffle(labels)
        G=[[23 if i==j else 3 if labels[i]==labels[j] else -1 for j in range(23)] for i in range(23)]
        d=bareiss(G)
        formula=Q(20)**(23-len(p))*prod(20+4*k for k in p)*(1-sum(Q(k,20+4*k) for k in p))
        ck(d==formula)
        # Reduced integer matrix 20I + (4I-J)D; compare with the large determinant.
        C=[[(20 if k==l else 0)+(4*(k==l)-1)*p[l] for l in range(len(p))] for k in range(len(p))]
        ck(d==20**(23-len(p))*bareiss(C))
    excluded=[tuple(x['partition']) for x in json.loads((root/'data/order23_template_moments.json').read_text())]
    labels_files=[root/'Hadamard/Certificates/Template5558.lean']+sorted((root/'Hadamard/Certificates/TemplateMatrices').glob('Template*.lean'))
    for f in labels_files:
        arr=list(map(int,re.search(r'def label\w+ .*? := !\[([^\]]+)\]',f.read_text(encoding='utf-8')).group(1).split(',')))
        sizes=tuple(Counter(arr)[i] for i in range(max(arr)+1))
        ck(sizes in excluded); excluded.remove(sizes)
        other=arr.copy(); rng.shuffle(other)
        unused={k:[i for i,t in enumerate(other) if t==k] for k in set(arr)}
        e=[unused[k].pop() for k in arr]
        ck(len(set(e))==23 and all(other[e[i]]==arr[i] for i in range(23)))
    ck(not excluded)
    cap=22*23**3-23*(1047-529)
    num=23**3*cap**22; den=22**22*23**46*2**44
    ck(cap==255760);ck(isqrt(num//den)==660238716);ck(num<den*(662671876)**2)
    for x in range(-23,24,2):
        ck(x*x%8==1)
        if x%4==3 and x not in (-1,3):ck(x*x>=25)
    ck(max(e for e in range(1047) if e%8==7)==1039)
    # Check the structural dichotomy for every simple graph on five vertices.
    from itertools import combinations,product
    edges=list(combinations(range(5),2))
    for bits in product((0,1),repeat=len(edges)):
        E={e for e,z in zip(edges,bits) if z}
        rel=lambda i,j:i==j or tuple(sorted((i,j))) in E
        induced=any(rel(i,j) and rel(j,k) and not rel(i,k) for i,j,k in product(range(5),repeat=3))
        classes={frozenset(j for j in range(5) if rel(i,j)) for i in range(5)}
        disjoint=all(a==b or not a.intersection(b) for a,b in product(classes,repeat=2))
        ck(induced== (not disjoint))
    print('R14: all 1255 concrete template determinants checked by independent Bareiss and reduced determinant; energy cutoff 1047, congruent cap 1039 (Lean pending)')
    return count
