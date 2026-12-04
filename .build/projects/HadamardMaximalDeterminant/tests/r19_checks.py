"""R19 exact checks for new certificates, signed directions and constructive seeds."""
import json,re
from itertools import combinations_with_replacement,product
IDS=(18,19,20,25,26,27,33,34)

def verify(root,bareiss,dot,rng):
    count=0
    def ck(x):
        nonlocal count
        assert x
        count+=1
    certs=json.loads((root/'data/r16_perturbation_profiles.json').read_text()); total=0
    for idx in IDS:
        c=certs[idx-1]; M=c['coeff']; r=len(M); pairs=list(combinations_with_replacement(range(r),2)); w=c['weights']; target=c['target'];good=0
        for x in product(*(range(-s,s+1,2) for s in c['sizes'])):
            q1=sum(M[i][j]*x[i]*x[j] for i,j in pairs if i==j)+2*sum(M[i][j]*x[i]*x[j] for i,j in pairs if i!=j)
            q2=sum(x[i]*M[i][j]*x[j] for i in range(r) for j in range(r))
            ck(q1==q2);total+=1
            if q1==3*c['den']:
                good+=1;ck(sum(w[k]*x[i]*x[j] for k,(i,j) in enumerate(pairs))%3==0)
        ck(good==2*c['allowed']);ck(sum(a*b for a,b in zip(w,target))%3!=0)
    # Evaluate every sign-reversal-reduced signed Gram direction on all 72
    # representatives. Compression into groups is exact, independent of realizability.
    ranges=json.loads((root/'data/r19_signed_ranges.json').read_text());visits=0
    for idx,c in enumerate(certs,1):
        p=c['candidate']['partition']; groups=c['groups']; sizes=c['sizes']; r=len(sizes)
        orig=[k for k,n in enumerate(p) for _ in range(n)]
        B=[[3 if u==v else c['candidate']['new'] if {u,v}=={0,1} else 3 if orig[groups[u][0]]==orig[groups[v][0]] else -1 for v in range(r)] for u in range(r)]
        s=[1]+[0]*(r-1);lo=10**10;hi=-10**10;seen=0
        def rec(k,z):
            nonlocal lo,hi,seen
            if k==r:
                lo=min(lo,z);hi=max(hi,z);seen+=1
                return
            cross=2*sum(B[k][j]*s[j] for j in range(k))
            for v in range(-sizes[k],sizes[k]+1,2):
                s[k]=v;rec(k+1,z+v*(B[k][k]*v+cross))
        rec(1,463);ck(seen==c['profile_count']);ck(ranges[idx-1]==[idx,lo,hi]);ck(87<=lo<=hi<=1583);visits+=seen
        # Verify compressed quadratic against direct matrix arithmetic on sample signs.
        lab={u:k for k,g in enumerate(groups) for u in g}
        G=[[23 if i==j else B[lab[i]][lab[j]] for j in range(23)] for i in range(23)]
        for _ in range(5):
            v=[rng.choice((-1,1)) for _ in range(23)];x=[sum(v[i] for i in g) for g in groups]
            direct=sum(v[i]*v[j]*G[i][j] for i in range(23) for j in range(23))
            ck(direct==460+sum(x[i]*B[i][j]*x[j] for i in range(r) for j in range(r)));ck(lo<=direct<=hi)
    ck(visits==1682416);count+=visits
    ck(min(x[1] for x in ranges)==199);ck(max(x[2] for x in ranges)==1087)
    for _ in range(32):
        A=[[rng.choice((-1,1)) for _ in range(23)] for _ in range(23)]
        s=[rng.choice((-1,1)) for _ in range(23)]; B=[[s[i]*x for x in A[i]] for i in range(23)]
        G=[[dot(a,b) for b in A] for a in A]
        ck(sum(s[i]*s[j]*G[i][j] for i in range(23) for j in range(23))==sum(sum(B[i][j] for i in range(23))**2 for j in range(23)))
        ck(abs(bareiss(B))==abs(bareiss(A)))
    src=(root/'Hadamard/Construction/PaleySeeds.lean').read_text(encoding='utf8')
    for n in (12,20):
        m=re.search(rf'def paley{n} : ZMatrix {n} := !!\[([^\]]+)\]',src)
        A=[[int(x.strip()) for x in row.split(',')] for row in m.group(1).split(';')]
        ck(len(A)==n and all(len(a)==n for a in A));ck(all(x in (-1,1) for a in A for x in a))
        for i in range(n):
            for j in range(n):ck(dot(A[i],A[j])==(n if i==j else 0))
        ck(abs(bareiss(A))==n**(n//2))
        # Direct doubling check (not a proof of the entire infinite family).
        D=[a+b for a,b in zip(A,A)]+[a+[-x for x in a] for a in A]
        for i in range(2*n):
            for j in range(2*n):ck(dot(D[i],D[j])==(2*n if i==j else 0))
    print(f'R19: 8 new edited-template proofs, {total} full-domain polynomial comparisons; {visits} signed directions across 72 representatives, no additional cut exclusions; Paley seeds 12 and 20 checked (new Lean proofs pending)')
    return count
