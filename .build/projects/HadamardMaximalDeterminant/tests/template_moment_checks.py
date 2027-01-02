"""Exact pure Ehlich-template column-profile sieve (not a Lean certificate).

Given G = diag(20 I + 4 J_k) - J, nonsingular and G=A A^T, each
column x of A satisfies x^T G^{-1} x = 1. With block sums s_i,
D_i=20+4 k_i, L=lcm(D_i), a_i=L/D_i and W=L-sum(k_i a_i),
this is exactly 3 L W - 4 W sum(a_i s_i^2) + 20 (sum(a_i s_i))^2=0.
Every column's feature vector consists of 1 and s_i s_j (i<=j).
Summing these vectors over columns gives (23, block Gram sums).
A mod-3 separating functional certifies that this is impossible.
"""
from itertools import product
from fractions import Fraction
from math import lcm, isqrt
import json
from pathlib import Path


def profiles(p):
    D = [20+4*k for k in p]
    L = lcm(*D)
    a = [L//d for d in D]
    W = L-sum(k*b for k,b in zip(p,a))
    assert W>0
    for s in product(*(range(-k,k+1,2) for k in p)):
        z = sum(b*x for b,x in zip(a,s))
        q = sum(b*x*x for b,x in zip(a,s))
        if 3*L*W-4*W*q+20*z*z == 0:
            yield s


def feature(s):
    return (1,)+tuple(s[i]*s[j] for i in range(len(s)) for j in range(i,len(s)))


def target(p):
    return (23,)+tuple(p[i]*(20+3*p[i]) if i==j else -p[i]*p[j]
                       for i in range(len(p)) for j in range(i,len(p)))


def separating_functional(fs, t):
    """Find a linear functional over F_3 annihilating all fs but not t."""
    basis={}
    def reduce(v):
        v=[x%3 for x in v]
        for i,b in sorted(basis.items()):
            c=v[i]
            if c: v=[(x-c*y)%3 for x,y in zip(v,b)]
        return v
    for f in fs:
        v=reduce(f)
        pivot=next((i for i,x in enumerate(v) if x),None)
        if pivot is not None:
            basis[pivot]=[x*pow(v[pivot],-1,3)%3 for x in v]
    rt=reduce(t)
    pivot=next((i for i,x in enumerate(rt) if x),None)
    if pivot is None: return None
    return [reduce([int(j==i) for j in range(len(t))])[pivot] for i in range(len(t))]


def verify(candidates, certificate_path):
    records=json.loads(Path(certificate_path).read_text())
    assert sorted(tuple(x['partition']) for x in records)==sorted(tuple(p) for _,p in candidates)
    checks=1
    total=0
    for r in records:
        p=tuple(r['partition']); w=r['weights']; t=target(p)
        assert len(w)==len(t) and all(x in (0,1,2) for x in w)
        assert r['target_residue']==sum(a*b for a,b in zip(w,t))%3!=0
        assert r['normalized_root']==dict((tuple(p),v) for v,p in candidates)[p]
        checks+=3
        allowed=0
        for s in profiles(p):
            # Independently re-evaluate the rational inverse quadratic form.
            D=[20+4*k for k in p]
            q=Fraction(23,20)-sum(Fraction(x*x,5*d) for x,d in zip(s,D))
            q+=sum(Fraction(x,d) for x,d in zip(s,D))**2/(1-sum(Fraction(k,d) for k,d in zip(p,D)))
            assert q==1
            assert sum(a*b for a,b in zip(w,feature(s)))%3==0
            checks+=2
            allowed+=1
        assert allowed==r['allowed_profiles']
        checks+=1
        total+=allowed
    print(f'Pure Ehlich template modular moment exclusions: {len(records)}/{len(candidates)}; admissible profiles checked: {total}; Python exact only')
    return checks
