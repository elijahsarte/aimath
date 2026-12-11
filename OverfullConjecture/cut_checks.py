"""R16: exact cut-port compatibility and small-side reduction, read-only."""
import json
from itertools import combinations
from critical_checks import ROOT, check, degrees, checked_coloring, witnesses
from overfull_checks import verify_coloring
def petersen_minus_vertex():
    p=sorted({tuple(sorted(e)) for i in range(5) for e in
              [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]})
    return [(a-1,b-1) for a,b in p if 0 not in (a,b)]


def localize(vertices, edges, terminals):
    ix={v:i for i,v in enumerate(vertices)}
    return [(ix[u],ix[v]) for u,v in edges], [ix[v] for v in terminals]


def port_patterns(vertices, edges, terminals, k):
    """Return explicit internal+port witnesses for equality (0) / difference (1).
    For equal ports use an extra (possibly parallel) edge; for distinct ports
    use a new common vertex. No search over all named palettes is needed.
    """
    e,t=localize(vertices,edges,terminals); n=len(vertices)
    out={}
    if t[0]!=t[1]:
        c=checked_coloring(n,e+[tuple(sorted(t))],k)
        if c is not None: out[0]=(c[:-1],(c[-1],c[-1]))
    c=checked_coloring(n+1,e+[(v,n) for v in t],k)
    if c is not None: out[1]=(c[:-2],tuple(c[-2:]))
    for p,(colors,ports) in out.items():
        check((ports[0]!=ports[1])==bool(p),'Wrong port pattern')
        check(verify_coloring(n+2,e+[(v,n+i) for i,v in enumerate(t)],k,colors+ports),'Invalid port coloring')
    return out


def glue(n, edges, a, b, cut, pa, pb, k):
    ca,xa=pa; cb,xb=pb
    mapping=dict(zip(xb,xa))
    check(len(mapping)==len(set(mapping.values())),'Noninjective palette map')
    mapping.update(zip([i for i in range(k) if i not in mapping], [i for i in range(k) if i not in mapping.values()]))
    check(len(mapping)==k and len(set(mapping.values()))==k,'Not a palette permutation')
    col=dict(zip(a,ca)); col.update(zip(b,[mapping[c] for c in cb])); col.update(zip(cut,xa))
    check(verify_coloring(n,edges,k,[col[e] for e in edges]),'Glued coloring invalid')


def analyze(n,edges,k,critical,r):
    deg=degrees(n,edges); support=[v for v in range(n) if deg[v]]
    if len(support)<2: return
    # Caller selects connected nonisolated support (critical or positive control).
    r['graphs']+=1
    if critical: r['critical']+=1
    global_overfull=bool(witnesses(n,edges,k))
    if critical:
        for v in support:
            rem=set(support)-{v}; seen={min(rem)}
            while True:
                more=seen|{b for e in edges if v not in e for a,b in (e,e[::-1]) if a in seen}
                if more==seen: break
                seen=more
            check(seen==rem,'Critical support has a cut vertex')
            r['vertex_deletion_connectivity']+=1
    for mask in range(1<<(len(support)-1)):
        A={support[0]}|{v for i,v in enumerate(support[1:]) if mask>>i&1}
        B=set(support)-A
        if not B: continue
        cut=[e for e in edges if (e[0] in A)!=(e[1] in A)]
        if critical: check(len(cut)>=2,'Critical graph has bridge or disconnected support')
        r['bipartitions']+=1
        if len(cut)!=2: continue
        a=[e for e in edges if set(e)<=A]; b=[e for e in edges if set(e)<=B]
        ta=[next(v for v in e if v in A) for e in cut]; tb=[next(v for v in e if v in B) for e in cut]
        pa=port_patterns(sorted(A),a,ta,k); pb=port_patterns(sorted(B),b,tb,k)
        r['two_cuts']+=1; r['port_pattern_queries']+=4
        if pa.keys()&pb.keys():
            for p in sorted(pa.keys()&pb.keys()):
                glue(n,edges,a,b,cut,pa[p],pb[p],k); r['gluing_witnesses']+=1
            check(not critical,'Critical graph has compatible ports')
        else:
            check(critical,'Colorable control has incompatible ports')
        if critical and len(A)>1 and len(B)>1:
            r['nontrivial_two_cuts']+=1
            check(len(set(ta))==len(set(tb))==2,'Critical nontrivial cut has repeated terminal')
        if not global_overfull:
            for X,ex,tx in ((A,a,ta),(B,b,tb)):
                if len(set(tx))!=2: continue
                ee,tt=localize(sorted(X),ex,tx); nx=len(X)
                ww=witnesses(nx+1,ee+[(v,nx) for v in tt],k)
                saturated=nx%2==0 and all(deg[v]==k for v in X)
                check(bool(ww)==saturated,'Path overfull equivalence failed')
                r['path_density_tests']+=1
                r['saturated_path_tests']+=bool(ww)
                added=tuple(sorted(tt))
                if added in ee: continue
                ww=witnesses(nx,ee+[added],k)
                tight=any(s.bit_count()%2 and all(s>>v&1 for v in tt) and sum(bool(s>>u&1 and s>>v&1) for u,v in ee)==k*(s.bit_count()//2) for s in range(1<<nx))
                check(bool(ww)==tight,'Edge overfull equivalence failed')
                r['edge_density_tests']+=1
                r['tight_edge_tests']+=bool(ww)
        if not critical: continue
        if not pa or not pb:
            # With two nontrivial sides, delete an internal edge on the opposite
            # side to establish feasibility. Only singleton sides permit this case.
            check(len(A)==1 or len(B)==1,'Nontrivial cut has empty port pattern')
            r['empty_pattern_side']+=1
            continue
        check({tuple(pa),tuple(pb)}=={(0,),(1,)},'Critical port patterns not complementary')
        r['opposite_patterns']+=1
        if len(A)==1 or len(B)==1: r['singleton_side']+=1; continue
        if 1 in pa:
            A,B,a,b,ta,tb,pa,pb=B,A,b,a,tb,ta,pb,pa
        # A forces same, B forces distinct. Adding a new vertex to A is noncolorable.
        ea, t=localize(sorted(A),a,ta); na=len(A)
        path=ea+[(v,na) for v in t]
        check(checked_coloring(na+1,path,k) is None,'Same-only side permits distinct ports')
        r['path_reductions']+=1
        wa=witnesses(na+1,path,k)
        if not global_overfull:
            saturated=na%2==0 and all(deg[v]==k for v in A)
            check(bool(wa)==saturated,'Path overfull equivalence failed')
            r['nonoverfull_path_equivalences']+=1
            if not wa: r['smaller_path_obstructions']+=1
        eb,t=localize(sorted(B),b,tb); nb=len(B); added=tuple(sorted(t))
        if added in eb:
            r['adjacent_terminal_obstructions']+=1; continue
        edge=eb+[added]
        check(checked_coloring(nb,edge,k) is None,'Distinct-only side permits same ports')
        r['edge_reductions']+=1
        wb=witnesses(nb,edge,k)
        if not global_overfull:
            tight=any(s.bit_count()%2 and all(s>>v&1 for v in t) and sum(bool(s>>u&1 and s>>v&1) for u,v in eb)==k*(s.bit_count()//2) for s in range(1<<nb))
            check(bool(wb)==tight,'Added edge overfull equivalence failed')
            r['nonoverfull_edge_equivalences']+=1
            check(not (wa and wb),'Two overfull reductions imply original overfull')
            r['smaller_obstruction_pairs']+=1


def fresh(n):
    return dict(n=n,**dict.fromkeys(('graphs','critical','vertex_deletion_connectivity','bipartitions','two_cuts','port_pattern_queries','gluing_witnesses','nontrivial_two_cuts','empty_pattern_side','opposite_patterns','singleton_side','path_reductions','edge_reductions','adjacent_terminal_obstructions','nonoverfull_path_equivalences','nonoverfull_edge_equivalences','smaller_path_obstructions','smaller_obstruction_pairs','path_density_tests','saturated_path_tests','edge_density_tests','tight_edge_tests'),0))


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    rows=[]
    from critical_checks import connected_support
    for n in range(9):
        row=fresh(n); pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            es=[e for i,e in enumerate(pairs) if mask>>i&1]; d=degrees(n,es); k=max(d,default=0)
            if k<2 or not connected_support(n,es,d): continue
            # Previously verified coverage includes all colorable / overfull classifications.
            w=witnesses(n,es,k)
            if w:
                if not all(checked_coloring(n,es[:i]+es[i+1:],k) is not None for i in range(len(es))): continue
                analyze(n,es,k,True,row)
            elif n<=6:
                check(checked_coloring(n,es,k) is not None,'Control not colorable')
                analyze(n,es,k,False,row)
        rows.append(row); print('[CUT] '+json.dumps(row),flush=True)
    n,es=9,petersen_minus_vertex()
    row=fresh(n); k=3
    check(not witnesses(n,es,k) and checked_coloring(n,es,k) is None,'Boundary classification')
    check(all(checked_coloring(n,es[:i]+es[i+1:],k) is not None for i in range(len(es))),'Boundary not critical')
    analyze(n,es,k,True,row); print('[CUT BOUNDARY] '+json.dumps(row),flush=True)
    # Replace a Petersen-minus-vertex edge with a K4 minus one edge gadget.
    # The gadget forces the two cut colors equal; the opposite side forces distinct.
    u,v=es[0]
    gadget=es[1:]+[(a,b) for a,b in combinations(range(9,13),2) if (a,b)!=(9,10)]+[(u,9),(v,10)]
    gadget.sort()
    check(not witnesses(13,gadget,3) and checked_coloring(13,gadget,3) is None,'Gadget classification')
    check(all(checked_coloring(13,gadget[:i]+gadget[i+1:],3) is not None for i in range(len(gadget))),'Gadget not critical')
    extra=fresh(13); analyze(13,gadget,3,True,extra)
    check(extra['smaller_obstruction_pairs']>0,'Gadget did not exercise nontrivial reductions')
    print('[CUT GADGET] '+json.dumps(extra),flush=True)
    return rows,row,extra

if __name__=='__main__': run()
