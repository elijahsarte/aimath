"""R19: exact tight odd-set contraction and independently constructed color glues."""
import json
from itertools import combinations, product
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts
from cut_checks import petersen_minus_vertex
from overfull_checks import verify_coloring, overfull_witness


def small_color(n, es, k):
    """At most four vertices, loopless multigraph, labeled edge occurrences."""
    check(n<=4,'small graph order')
    groups=[[] for _ in range(6)]
    pairs=list(combinations(range(4),2)); ix={e:i for i,e in enumerate(pairs)}
    for i,e in enumerate(es): groups[ix[e]].append(i)
    col=[-1]*len(es); used=0
    for a,b in [(0,5),(1,4),(2,3)]:
        for g in (groups[a],groups[b]):
            for j,i in enumerate(g): col[i]=used+j
        used+=max(len(groups[a]),len(groups[b]))
    d=max(degrees(n,es),default=0)
    tri=max((sum(a in t and b in t for a,b in es) for t in combinations(range(4),3)),default=0)
    check(used==max(d,tri),'opposite-pair chromatic index formula')
    check((used<=k)==(d<=k and overfull_witness(n,es,k) is None),'small density equivalence')
    check(verify_coloring(n,es,used,col),'small factorization')
    return tuple(col) if used<=k else None


def inspect(n,es,k,row,expected_color):
    row['graphs']+=1
    if not k: return
    ec=counts(n,es)
    if any(e>k*(s.bit_count()//2) for s,e in enumerate(ec)): return
    row['nonoverfull']+=1
    d=degrees(n,es)
    original=checked_coloring(n,es,k)
    check((original is not None)==expected_color,'original classification')
    for S in range(1,(1<<n)-1):
        s=S.bit_count()
        if s<3 or s%2==0 or ec[S]!=k*(s//2): continue
        row['proper_tight']+=1
        A=[v for v in range(n) if S>>v&1]; B=[v for v in range(n) if not S>>v&1]
        ai={v:i for i,v in enumerate(A)}; bi={v:i+1 for i,v in enumerate(B)}
        inside=[i for i,(u,v) in enumerate(es) if u in ai and v in ai]
        ins=set(inside); outside=[i for i in range(len(es)) if i not in ins]
        ie=[(ai[es[i][0]],ai[es[i][1]]) for i in inside]
        ce=[tuple(sorted(bi.get(v,0) for v in es[i])) for i in outside]
        m=len(B)+1
        check(all(a<b for a,b in ce),'contraction loops')
        deg=degrees(m,ce); cut=deg[0]; deficiency=sum(k-d[v] for v in A)
        check(cut+deficiency==k and max(deg)<=k,'contraction degree cap')
        check(s>=k,'tight size bound')
        row['degree_identities']+=1
        masks=[(1<<a)|(1<<b) for a,b in ce]
        for T in range(1,1<<m):
            if T.bit_count()%2==0: continue
            U=sum(1<<v for v in B if T>>bi[v]&1)
            if T&1: U|=S
            cnt=sum(T&e==e for e in masks)
            check(U.bit_count()%2==1 and ec[U]==cnt+(ec[S] if T&1 else 0),'expanded edge identity')
            check(k*(T.bit_count()//2)-cnt==k*(U.bit_count()//2)-ec[U]>=0,'expanded slack identity')
            row['expanded_odd_sets' if T&1 else 'external_odd_sets']+=1
        simple=len(set(ce))==len(ce)
        row['simple_contractions' if simple else 'parallel_contractions']+=1
        row['small_contractions']+=int(m<=4)
        if original is not None:
            check(verify_coloring(s,ie,k,[original[i] for i in inside]),'internal restriction')
            check(verify_coloring(m,ce,k,[original[i] for i in outside]),'quotient restriction')
            row['restrictions']+=1
        ci=checked_coloring(s,ie,k)
        cc=small_color(m,ce,k) if m<=4 else checked_coloring(m,ce,k)
        if ci is None or cc is None:
            check(not expected_color,'colorable original must have colorable factors')
            row['inside_obstructions']+=int(ci is None); row['quotient_obstructions']+=int(cc is None)
            continue
        missing={v:set(range(k)) for v in A}
        for i,c in zip(inside,ci):
            for v in es[i]: missing[v].remove(c)
        check(sorted(c for cs in missing.values() for c in cs)==list(range(k)),'tight unique missing vertex per color')
        assignment={}; unused={v:sorted(cs) for v,cs in missing.items()}
        for i,e,c in zip(outside,ce,cc):
            if 0 not in e: continue
            v=next(v for v in es[i] if v in ai)
            check(c not in assignment and bool(unused[v]),'cut palette assignment')
            assignment[c]=unused[v].pop()
        check(len(set(assignment.values()))==len(assignment)==cut,'cut injection')
        assignment.update(zip([c for c in range(k) if c not in assignment],[c for c in range(k) if c not in assignment.values()]))
        check(set(assignment)==set(assignment.values())==set(range(k)),'palette bijection')
        col=[-1]*len(es)
        for i,c in zip(inside,ci): col[i]=c
        for i,c in zip(outside,cc): col[i]=assignment[c]
        check(verify_coloring(n,es,k,col),'invalid combined coloring')
        check(expected_color,'noncolorable boundary glued')
        row['glues']+=1


def fresh(n):
    return dict(n=n,**dict.fromkeys('graphs nonoverfull proper_tight degree_identities expanded_odd_sets external_odd_sets simple_contractions parallel_contractions small_contractions glues restrictions inside_obstructions quotient_obstructions'.split(),0))


def run():
    rows=[]
    for n,ms in enumerate(reps()):
        r=fresh(n)
        for mask in ms:
            es=edges_of(n,mask); inspect(n,es,max(degrees(n,es),default=0),r,True)
        rows.append(r); print('[CONTRACTION] '+json.dumps(r),flush=True)
    p=petersen_minus_vertex(); u,v=p[0]
    gadget=sorted(p[1:]+[(a,b) for a,b in combinations(range(9,13),2) if (a,b)!=(9,10)]+[(u,9),(v,10)])
    boundaries=[]
    for n,es in [(9,p),(10,p),(13,gadget)]:
        check(checked_coloring(n,es,3) is None,'boundary classification')
        r=fresh(n); inspect(n,es,3,r,False); boundaries.append(r)
        print('[CONTRACTION BOUNDARY] '+json.dumps(r),flush=True)
    check(boundaries[1]['inside_obstructions']>0 and boundaries[2]['quotient_obstructions']>0,'both obstruction directions required')
    controls=0
    for mult in product(range(4),repeat=6):
        es=[e for e,t in zip(combinations(range(4),2),mult) for _ in range(t)]
        d=max(degrees(4,es)); c=small_color(4,es,d)
        check((c is not None)==(checked_coloring(4,es,d) is not None),'independent multigraph search mismatch')
        controls+=1
    print('[MULTIGRAPH CONTROLS] '+str(controls),flush=True)
    return rows,boundaries,controls

if __name__=='__main__': run()
