"""R16: dependency-free exact verification of the edited-template inverse certificates.

All profiles with first singleton +1 are enumerated. Global sign reversal
preserves both quadratic forms and all second moments, so this is exhaustive
for the necessary conditions. These checks are not Lean certification.
"""
from itertools import combinations_with_replacement
from math import prod
import json


def verify(root, bareiss, dot, rng):
    count = 0
    def ck(test):
        nonlocal count
        assert test
        count += 1
    def key(x):
        p = x['partition']; a,b = x['blocks']
        return (tuple(p),p[a],p[b],a==b,x['new'])
    cases=json.loads((root/'data/r15_single_pair.json').read_text())['survivors']
    certs=json.loads((root/'data/r16_perturbation_profiles.json').read_text())
    ck(len(certs)==72)
    ck({key(c['candidate']) for c in certs}=={key(x) for x in cases})
    profiles=allowed=empty=0
    for cert in certs:
        x=cert['candidate']; p=x['partition']; a,b=x['blocks']; sizes=cert['sizes']; groups=cert['groups']; r=len(sizes)
        ck(x in cases)
        lab=[u for u,n in enumerate(p) for _ in range(n)]
        i=lab.index(a); j=lab.index(b) if a!=b else i+1
        ck(groups[0]==[i] and groups[1]==[j]); ck(sorted(k for g in groups for k in g)==list(range(23)))
        ck(sizes==list(map(len,groups)))
        gidx={k:u for u,g in enumerate(groups) for k in g}
        G=[[23 if u==v else x['new'] if {u,v}=={i,j} else 3 if lab[u]==lab[v] else -1 for v in range(23)] for u in range(23)]
        M=cert['coeff']; D=cert['den']; ck(D>0); ck(M==[list(col) for col in zip(*M)])
        K=[[(D if u==v else 0)-M[gidx[u]][gidx[v]] for v in range(23)] for u in range(23)]
        for u in range(23):
            for v in range(23):
                ck(sum(G[u][z]*K[z][v] for z in range(23))==(20*D if u==v else 0))
        ck(bareiss(G)==(2**22*x['normalized_root'])**2)
        pairs=list(combinations_with_replacement(range(r),2))
        target=[sum(G[u][v] for u in groups[a] for v in groups[b]) for a,b in pairs]+[23]
        w=cert['weights']; ck(cert['prime']==3); ck(target==cert['target']); ck(len(w)==len(target)); ck(sum(a*b for a,b in zip(w,target))%3!=0)
        s=[1]+[0]*(r-1); checked=good=0
        def traverse(k,q):
            nonlocal checked,good
            if k==r:
                checked+=1
                if q==3*D:
                    good+=1
                    ck((sum(w[t]*s[a]*s[b] for t,(a,b) in enumerate(pairs))+w[-1])%3==0)
                return
            cross=2*sum(M[k][t]*s[t] for t in range(k))
            for z in range(-sizes[k],sizes[k]+1,2):
                s[k]=z
                traverse(k+1,q+z*(M[k][k]*z+cross))
        traverse(1,M[0][0]); ck(checked==prod(n+1 for n in sizes)//2==cert['profile_count']); ck(good==cert['allowed'])
        profiles+=checked; allowed+=good; empty+=good==0
    ck((profiles,allowed,empty)==(1682416,2199,7))
    # Each visited profile is an independent exact equation comparison.
    count+=profiles
    print(f'R16: 72 edited-template representatives; {profiles} sign-reversal-reduced profiles, {allowed} admissible, {empty} empty; all 72 modulo-3 exclusions independently checked (not Lean)')
    return count
