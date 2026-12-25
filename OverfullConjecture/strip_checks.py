"""R29: exact small subcubic critical cores and degree-four induction strip.
No input coloring, no generated files, standard library only.
"""
import json
from functools import lru_cache
from itertools import combinations, permutations, product
from critical_checks import ROOT, check, degrees, checked_coloring, connected_support
from oddset_checks import counts, matchings
from overfull_checks import verify_coloring
from block_induction_checks import bipartition
from degree_profile_checks import boundary_edges
from safe_matching_checks import constraints, optimum
from residual_witness_checks import structural


def degree_graphs(caps):
    """Enumerate exactly every labeled simple graph with prescribed degrees."""
    def go(i, d, edges):
        if i==len(d):
            yield tuple(edges); return
        avail=[j for j in range(i+1,len(d)) if d[j]>0]
        for S in combinations(avail,d[i]):
            rest=list(d); rest[i]=0
            for j in S: rest[j]-=1
            if any(x>len(d)-i-2 for x in rest[i+1:]): continue
            yield from go(i+1,rest,edges+[(i,j) for j in S])
    yield from go(0,list(caps),[])


@lru_cache(None)
def degree_count(caps):
    """Independent last-vertex recursion with residual-capacity symmetry."""
    if not caps: return 1
    ans=0; d=caps[-1]; rest=caps[:-1]
    for S in combinations([i for i,x in enumerate(rest) if x],d):
        selected=set(S)
        ans+=degree_count(tuple(sorted(x-(i in selected) for i,x in enumerate(rest))))
    return ans


def make_core(b,direct):
    m=b-3
    return tuple(sorted(tuple(direct)+tuple((i,m+i//2) for i in range(6))))


def normalized_direct(b,direct):
    """Canonical under all pair permutations, pair flips and free-major permutations."""
    m=b-3; direct=set(direct); best=None
    for p in permutations(range(3)):
        for flips in product(range(2),repeat=3):
            for tail in permutations(range(6,m)):
                f=tuple(2*p[i//2]+((i%2)^flips[i//2]) for i in range(6))+tail
                out=tuple(sorted(tuple(sorted((f[u],f[v]))) for u,v in direct))
                if best is None or out<best: best=out
    return best


def nonoverfull(n,edges,k):
    return all(e<=k*(s.bit_count()//2) for s,e in enumerate(counts(n,edges)) if s.bit_count()%2)


def independent_three(n,edges):
    """A 3-coloring iff a degree-3-saturating matching leaves a bipartite graph."""
    d=degrees(n,edges); major={v for v in range(n) if d[v]==3}; examined=0
    for M in matchings(n,edges):
        examined+=1
        if not major<={v for e in M for v in e}: continue
        rem=[e for e in edges if e not in M]
        if bipartition(n,rem) is not None: return True,examined
    return False,examined


def normalize_core(n,edges):
    d=degrees(n,edges); low=[i for i,x in enumerate(d) if x==2]
    if len(low)!=3 or any(x not in (2,3) for x in d): return None
    pairs=[sorted(v if u==w else u for u,v in edges if w in (u,v)) for w in low]
    flat=[v for p in pairs for v in p]
    if len(set(flat))!=6 or any(d[v]!=3 for v in flat): return None
    ordered=flat+[v for v,x in enumerate(d) if x==3 and v not in flat]
    index={v:i for i,v in enumerate(ordered)}
    direct=tuple(sorted(tuple(sorted((index[u],index[v]))) for u,v in edges if u in index and v in index))
    return normalized_direct(n,direct)


def critical_support_prune(n,edges,l):
    """Preserve every l-critical support (conditional on Vizing adjacency lemma)."""
    adj=[set() for _ in range(n)]
    for u,v in edges: adj[u].add(v); adj[v].add(u)
    active=set(range(n)); rounds=0
    while active:
        major={v for v in active if len(adj[v]&active)==l}
        bad={v for v in active if len(adj[v]&major)<2}
        if not bad: break
        active-=bad; rounds+=1
    return active,rounds


def prune_controls(atlas):
    rows=[]
    for n in range(2,9):
        row=dict(n=n,graphs=0,empty=0,shrunk=0,rounds=0,empty_colorings=0,critical_preserved=0)
        pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            e=tuple(edge for i,edge in enumerate(pairs) if mask>>i&1)
            l=max(degrees(n,e),default=0)
            if l<2: continue
            row['graphs']+=1
            active,r=critical_support_prune(n,e,l); row['rounds']+=r
            row['shrunk']+=len(active)<n
            if not active:
                row['empty']+=1
                check(checked_coloring(n,e,l) is not None,'empty critical support not colorable')
                row['empty_colorings']+=1
            elif checked_coloring(n,e,l) is None:
                # Construct a deletion-critical subgraph independently and check
                # its full nonisolated support survived pruning.
                C=e
                for edge in e:
                    T=tuple(f for f in C if f!=edge)
                    if checked_coloring(n,T,l) is None: C=T
                check(C and {v for f in C for v in f}<=active,'critical support lost')
                row['critical_preserved']+=1
        rows.append(row)
    controls=[]
    for l in range(3,9):
        n=3*l
        # A spanning odd-cycle-containing 2-connected block, of degree l,
        # with chords from vertex zero. Add a matching edge at zero to G.
        H=tuple(sorted({tuple(sorted((v,(v+1)%n))) for v in range(n)}|{(0,v) for v in range(2,l)}))
        G=tuple(sorted(H+((0,l),)))
        check(max(degrees(n,H))==l and max(degrees(n,G))==l+1 and n<3*(l+1),'pruning control degree')
        check(bipartition(n,H) is None,'pruning control bipartite')
        active,r=critical_support_prune(n,H,l)
        check(not active,'large-block pruning failed')
        c=checked_coloring(n,H,l)
        check(c is not None,'pruned block coloring failed')
        colors=dict(zip(H,c)); colors[0,l]=l
        check(verify_coloring(n,G,l+1,[colors[e] for e in G]),'pruned extension failed')
        controls.append(dict(n=n,k=l+1,rounds=r,remaining=len(active)))
    print('[SUPPORT PRUNING] '+json.dumps(rows),flush=True)
    print('[PRUNING CONTROLS] '+json.dumps(controls),flush=True)
    return rows,controls


def catalog():
    rows=[]; patterns={}
    for b in (9,11):
        caps=(2,)*6+(3,)*(b-9); seen=set(); hist={}
        row=dict(n=b,configurations=0,independent_count=degree_count(tuple(sorted(caps))),colorable=0,noncolorable=0,overfull_noncolorable=0,noncritical_nonoverfull=0,critical_nonoverfull=0,independent_matching_checks=0,deletion_checks=0,canonical_patterns=0)
        for direct in degree_graphs(caps):
            check(direct not in seen and degrees(b-3,direct)==list(caps),'degree generation invalid'); seen.add(direct)
            e=make_core(b,direct); row['configurations']+=1
            check(degrees(b,e)==[3]*(b-3)+[2]*3,'core degree mismatch')
            c=checked_coloring(b,e,3); ok,steps=independent_three(b,e)
            row['independent_matching_checks']+=steps
            check(ok==(c is not None),'independent 3-color search disagreement')
            if ok: row['colorable']+=1; continue
            row['noncolorable']+=1
            if not nonoverfull(b,e,3): row['overfull_noncolorable']+=1; continue
            deletion=[]
            for i in range(len(e)):
                h=e[:i]+e[i+1:]; col=checked_coloring(b,h,3)
                ok2,steps=independent_three(b,h); row['independent_matching_checks']+=steps
                check(ok2==(col is not None),'deletion search disagreement')
                deletion.append(ok2); row['deletion_checks']+=1
            if not all(deletion): row['noncritical_nonoverfull']+=1; continue
            check(connected_support(b,e,degrees(b,e)),'critical core disconnected')
            row['critical_nonoverfull']+=1
            key=normalized_direct(b,direct); hist[key]=hist.get(key,0)+1
        check(len(seen)==row['independent_count'],'degree enumeration incomplete')
        check(row['configurations']==row['colorable']+row['noncolorable'] and row['noncolorable']==row['overfull_noncolorable']+row['noncritical_nonoverfull']+row['critical_nonoverfull'],'catalog partition')
        row['canonical_patterns']=len(hist)
        patterns[b]=tuple(sorted(hist))
        rows.append(dict(row,patterns=[dict(direct=[list(e) for e in key],multiplicity=hist[key]) for key in sorted(hist)]))
        print('[STRIP CATALOG] '+json.dumps(rows[-1]),flush=True)
    return rows,patterns


def obstruction(n,edges,patterns):
    """Find an induced catalog core in a non-overfull subcubic graph.
    Every catalog core has 3*(b-1)/2 edges. An extra internal edge would
    violate non-overfullness, so checking induced subgraphs suffices.
    """
    check(n<=11 and max(degrees(n,edges),default=0)<=3,'strip premise')
    for b in (9,11):
        if not patterns[b]: continue
        for S0 in combinations(range(n),b):
            S=set(S0); es=tuple(e for e in edges if set(e)<=S)
            if len(es)!=(3*b-3)//2: continue
            idx={v:i for i,v in enumerate(S0)}
            sub=tuple((idx[u],idx[v]) for u,v in es)
            key=normalize_core(b,sub)
            if key is not None and key in patterns[b]: return es
    return None


def strip_selection(n,G,patterns):
    """Graph-only safe matching with an extra induced-core avoidance gate."""
    check(9<=n<=11 and max(degrees(n,G))==4 and nonoverfull(n,G,4),'degree-four strip premise')
    major,slack,old,_=constraints(n,G,4)
    _,keep,_,_=structural(n,G,4,major,slack)
    rows=sorted(set([(s,t) for s,t in old if not t]+keep),key=lambda z:(z[1],z[0]))
    first,_,_,_,_=optimum(n,G,major,rows)
    def classify(M):
        covered={v for e in M for v in e}
        if any(v not in covered for v in range(n) if major>>v&1): return 'degree'
        H=tuple(e for e in G if e not in M)
        if not nonoverfull(n,H,3): return 'density'
        if obstruction(n,H,patterns) is not None: return 'core'
        return 'good'
    first_status=classify(first)
    hist=dict(degree=0,density=0,core=0,good=0)
    witness=first if first_status=='good' else None
    for M in matchings(n,G):
        status=classify(M); hist[status]+=1
        if status=='good' and witness is None: witness=M
    check(witness is not None,'no good matching found in strip control')
    H=tuple(e for e in G if e not in witness); col=checked_coloring(n,H,3)
    check(col is not None,'good residual not colorable')
    colors=dict(zip(H,col)); colors.update({e:3 for e in witness})
    check(verify_coloring(n,G,4,[colors[e] for e in G]),'strip coloring witness invalid')
    return first_status,hist,witness


def check_residual(n,edges,patterns):
    if not nonoverfull(n,edges,3): return 'overfull'
    bad=obstruction(n,edges,patterns)
    c=checked_coloring(n,edges,3)
    check((bad is None)==(c is not None),'strip catalog obstruction equivalence')
    if bad is not None:
        check(set(bad)<=set(edges) and checked_coloring(n,bad,3) is None,'invalid obstruction witness')
        return 'core'
    return 'colorable'


def run():
    rows,patterns=catalog()
    check(normalize_core(9,boundary_edges()) in patterns[9],'Petersen boundary absent')
    # All atlas graphs at order <=8 whose degree is <=3, at fixed palette three.
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    small=[]
    for n in range(9):
        pairs=list(combinations(range(n),2)); row=dict(n=n,graphs=0,colorable=0,overfull=0,core=0)
        for mask in atlas[str(n)]:
            es=tuple(e for i,e in enumerate(pairs) if mask>>i&1)
            if max(degrees(n,es),default=0)>3: continue
            row['graphs']+=1; row[check_residual(n,es,patterns)]+=1
        check(row['graphs']==row['colorable']+row['overfull'] and not row['core'],'small strip classification')
        small.append(row)
    # Every catalog representative, both deletion and positive controls.
    controls=[]
    for b,keys in patterns.items():
        for key in keys:
            core=make_core(b,key)
            check(check_residual(b,core,patterns)=='core','core not recognized')
            for i in range(len(core)):
                check(check_residual(b,core[:i]+core[i+1:],patterns)=='colorable','core deletion not recognized')
            for n in range(b,12):
                check(check_residual(n,core,patterns)=='core','isolated vertices hide core')
            # Add one edge between two saturated vertices; removing that edge is
            # safe but its residual is not colorable. Search for a better matching.
            d=degrees(b,core); chosen=None
            for e in combinations([v for v in range(b) if d[v]==3],2):
                if e in core: continue
                G=tuple(sorted(core+(e,)))
                if nonoverfull(b,G,4): chosen=(e,G); break
            check(chosen is not None,'no degree-four control')
            extra,G=chosen
            check(max(degrees(b,G))==4 and b<12 and check_residual(b,core,patterns)=='core','degree-four control invalid')
            major,slack,kept,_=constraints(b,G,4)
            # Search graph-only, not using a pre-existing coloring.
            safe=bad=good=0; witness=None; total=0
            for M in matchings(b,G):
                total+=1; covered={v for e in M for v in e}
                if any(v not in covered for v in range(b) if major>>v&1): continue
                H=tuple(e for e in G if e not in M)
                if not nonoverfull(b,H,3): continue
                safe+=1
                if obstruction(b,H,patterns) is not None: bad+=1; continue
                good+=1
                if witness is None: witness=M
            check(bad>0 and good>0 and safe==bad+good,'strip control requires both types')
            H=tuple(e for e in G if e not in witness); c=checked_coloring(b,H,3)
            check(c is not None,'good residual not colorable')
            colors=dict(zip(H,c)); colors.update({e:3 for e in witness})
            check(verify_coloring(b,G,4,[colors[e] for e in G]),'four-color extension invalid')
            controls.append(dict(n=b,core=[list(e) for e in core],added=list(extra),matchings=total,safe=safe,blocked=bad,good=good,witness=[list(e) for e in witness]))
    # Every single-edge extension of a canonical obstruction that raises
    # maximum degree to four; include order 10 and 11 padded order-9 controls.
    extension_rows=[]
    for b,keys in patterns.items():
        for ix,key in enumerate(keys):
            core=make_core(b,key); d=degrees(b,core)
            for n in range(b,12):
                row=dict(n=n,base_order=b,pattern=ix,graphs=0,first_good=0,first_core=0,first_density=0,first_degree=0,matchings=0,degree=0,density=0,core=0,good=0,verified_extensions=0)
                for extra in combinations(range(n),2):
                    if extra in core or not any(v<b and d[v]==3 for v in extra): continue
                    G=tuple(sorted(core+(extra,)))
                    if not nonoverfull(n,G,4): continue
                    status,hist,witness=strip_selection(n,G,patterns)
                    row['graphs']+=1; row['first_'+status]+=1
                    for name,val in hist.items(): row[name]+=val
                    row['matchings']+=sum(hist.values()); row['verified_extensions']+=1
                check(row['graphs']==row['verified_extensions'] and row['first_degree']==0,'extension control coverage')
                extension_rows.append(row)
    print('[STRIP SMALL] '+json.dumps(small),flush=True)
    print('[STRIP CONTROLS] '+json.dumps(controls),flush=True)
    print('[STRIP EXTENSIONS] '+json.dumps(extension_rows),flush=True)
    pruned,prune_examples=prune_controls(atlas)
    return dict(catalog=rows,small=small,controls=controls,extensions=extension_rows,pruning=pruned,pruning_controls=prune_examples)

if __name__=='__main__': run()
