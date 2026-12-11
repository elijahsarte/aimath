"""R18: read-only fixed-palette saturation and maximal tight-set blocks."""
import json
from itertools import combinations
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts
from cut_checks import petersen_minus_vertex
from overfull_checks import verify_coloring


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull eligible_nonoverfull addition_tests blocked allowed already_maximal greedy_added saturated_extensions blocked_final deficient_blocks block_pairs deficiency_bounds odd_order_bounds max_deficiency max_deficient_count coloring_witnesses'.split(),0))


def tight_sets(n,k,ec):
    return [s for s in range(1,1<<n) if s.bit_count()%2 and ec[s]==k*(s.bit_count()//2)]


def inspect(n,k,edges,row,expect_color=True):
    row['graphs']+=1
    if not k: return
    ec=counts(n,edges); cap=[k*(s.bit_count()//2) for s in range(1<<n)]
    if any(e>c for e,c in zip(ec,cap)): return
    row['nonoverfull']+=1; row['eligible_nonoverfull']+=int(n<3*k)
    d=degrees(n,edges); check(max(d,default=0)<=k,'Initial degree cap')
    em=set(edges); tight=tight_sets(n,k,ec)
    for u,v in combinations(range(n),2):
        if (u,v) in em or max(d[u],d[v])>=k: continue
        blocked=any(s>>u&1 and s>>v&1 for s in tight)
        direct=any(e>c for e,c in zip(counts(n,edges+[(u,v)]),cap))
        check(blocked==direct,'Addition equivalence')
        row['addition_tests']+=1; row['blocked' if blocked else 'allowed']+=1
    for u,v in combinations(range(n),2):
        if (u,v) in em or max(d[u],d[v])>=k: continue
        if any(s>>u&1 and s>>v&1 for s in tight): continue
        em.add((u,v)); d[u]+=1; d[v]+=1; row['greedy_added']+=1
        mask=(1<<u)|(1<<v)
        for s in range(1<<n):
            if s&mask==mask: ec[s]+=1
        tight=tight_sets(n,k,ec)
    final=sorted(em)
    check(set(edges)<=em and d==degrees(n,final) and ec==counts(n,final),'Bookkeeping')
    check(all(e<=c for e,c in zip(ec,cap)) and max(d,default=0)<=k,'Invalid extension')
    row['already_maximal']+=int(len(em)==len(edges)); row['saturated_extensions']+=1
    low=[v for v in range(n) if d[v]<k]; r=len(low); blocks={}
    for v in low:
        containing=[s for s in tight if s>>v&1]; union=0
        for s in containing: union|=s
        check(union in containing,'Tight union closure')
        blocks.setdefault(union,[]).append(v)
    for s,vs in blocks.items():
        check(vs==[v for v in low if s>>v&1],'Block membership')
    for s,t in combinations(blocks,2):
        check(not any((s&t)>>v&1 for v in low) and (s&t).bit_count()%2==0,'Block intersection')
        row['block_pairs']+=1
    for u,v in combinations(low,2):
        if (u,v) in em: continue
        check(any(s>>u&1 and s>>v&1 for s in tight),'Not saturated')
        check(any(u in vs and v in vs for vs in blocks.values()),'Cross-block nonedge')
        row['blocked_final']+=1
    D=sum(k-d[v] for v in low)
    for s,vs in blocks.items():
        b=len(vs); Ds=sum(k-d[v] for v in vs)
        cut=sum(bool(s>>u&1)!=bool(s>>v&1) for u,v in final)
        check(Ds+cut==k and cut>=b*(r-b),'Tight cut and cross-block count')
        check(r<=b*(r-b+1)<=Ds+b*(r-b)<=k,'Block size bound')
        check(Ds<=b*(k-r+1),'Block deficiency bound')
        row['deficient_blocks']+=1
    check(r<=k and D<=r*(k-r+1)<=(k+1)**2//4,'Total deficiency bound')
    row['deficiency_bounds']+=1
    if n%2:
        check(D>=k and (D==k or len(blocks)>=2),'Odd order bound')
        row['odd_order_bounds']+=1
    row['max_deficiency']=max(row['max_deficiency'],D); row['max_deficient_count']=max(row['max_deficient_count'],r)
    if expect_color:
        c=checked_coloring(n,final,k)
        check(c is not None,'Extension not colorable')
        col=dict(zip(final,c)); check(verify_coloring(n,edges,k,[col[e] for e in edges]),'Restriction coloring')
        row['coloring_witnesses']+=1
    else:
        check(checked_coloring(n,edges,k) is None and checked_coloring(n,final,k) is None,'Boundary classification')


def sharp_examples():
    for k in range(1,41):
        r=(k+1)//2; n=2*k+r
        es=[(a,k+b) for a in range(k) for b in range(k)]+list(combinations(range(2*k,n),2))
        check(verify_coloring(n,es,k,[(u+v)%k for u,v in es]),'Sharpness coloring')
        d=degrees(n,es); low=[v for v in range(n) if d[v]<k]; em=set(es)
        check(len(low)==r and all(e in em for e in combinations(low,2)),'Sharpness maximality')
        check(sum(k-x for x in d)==(k+1)**2//4,'Sharpness value')
    return 40


def run():
    rows=[]; fixed=[]
    for n,ms in enumerate(reps()):
        row=fresh(n); extra=fresh(n)
        for m in ms:
            es=edges_of(n,m); k=max(degrees(n,es),default=0)
            inspect(n,k,es,row)
            if n<=6:
                for l in range(k+1,n): inspect(n,l,es,extra)
        rows.append(row); fixed.append(extra)
        print('[SATURATION] '+json.dumps(row),flush=True)
        if n<=6: print('[FIXED PALETTE] '+json.dumps(extra),flush=True)
    p=petersen_minus_vertex(); u,v=p[0]
    gadget=sorted(p[1:]+[(a,b) for a,b in combinations(range(9,13),2) if (a,b)!=(9,10)]+[(u,9),(v,10)])
    boundary=[]
    for n,es in [(9,p),(13,gadget)]:
        row=fresh(n); inspect(n,3,es,row,False)
        check(row['saturated_extensions']==1,'Boundary missing')
        boundary.append(row); print('[SATURATION BOUNDARY] '+json.dumps(row),flush=True)
    sharp=sharp_examples(); print('[SATURATION SHARPNESS] '+str(sharp),flush=True)
    return rows,fixed,boundary,sharp

if __name__=='__main__': run()
