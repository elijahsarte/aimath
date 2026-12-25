"""R20: Hall extension of a simple exterior to a star-multigraph quotient."""
import json
from itertools import combinations, product
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts
from cut_checks import petersen_minus_vertex
from overfull_checks import verify_coloring, overfull_witness


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull proper_tight quotients hall_subsets parity_bounds large_subset_bounds degree_sufficient structural_sufficient disjoint_palette_sufficient fixed_color_extensions fixed_color_failures exact_fallback_colorable exact_fallback_obstruction all_colorings_obstructed cyclic_deficiency_cases cyclic_recolorings'.split(),0))


def cyclic_deficiency(t,ext,mult,k,col,row):
    """Constructive sufficient condition D=k-cut >= t-2 for t>=3."""
    c=sum(mult); D=k-c
    if t<3 or D<t-2: return
    ports=[v for v,m in enumerate(mult) for _ in range(m)]
    active=[v for v,m in enumerate(mult) if m]
    if k<t:
        check(c<=1,'Small palette cut bound')
        cc=list(col)
    else:
        # Place two different port-bearing vertices at labels 0 and 1.
        order=active[:2]+[v for v in range(t) if v not in active[:2]]
        labels={v:i for i,v in enumerate(order)}
        check(len(labels)==t,'Cyclic relabeling')
        cc=[(labels[u]+labels[v])%t for u,v in ext]
        check(verify_coloring(t,ext,k,cc),'Cyclic exterior coloring')
        row['cyclic_recolorings']+=1
    used=[set() for _ in range(t)]
    for (u,v),a in zip(ext,cc): used[u].add(a); used[v].add(a)
    owners={}
    def augment(i,seen):
        for a in range(k):
            if a in used[ports[i]] or a in seen: continue
            seen.add(a)
            if a not in owners or augment(owners[a],seen): owners[a]=i; return True
        return False
    check(all(augment(i,set()) for i in range(len(ports))),'Cyclic deficiency extension failed')
    pc=[-1]*len(ports)
    for a,i in owners.items(): pc[i]=a
    check(verify_coloring(t+1,ext+[(v,t) for v in ports],k,cc+pc),'Cyclic quotient coloring')
    row['cyclic_deficiency_cases']+=1


def extend(t, ext, mult, k, col, row):
    """Vertex labels 0..t-1 outside; new star vertex t. Each port is an edge occurrence."""
    check(verify_coloring(t,ext,k,col),'Exterior coloring')
    d=degrees(t,ext); c=sum(mult); D=k-c
    check(c<=k and all(a+b<=k for a,b in zip(d,mult)),'Quotient degree cap')
    used=[0]*t
    for (u,v),a in zip(ext,col): used[u]|=1<<a; used[v]|=1<<a
    ports=[v for v,m in enumerate(mult) for _ in range(m)]
    full=(1<<k)-1; extcounts=counts(t,ext)
    hall=True; deg_ok=True; structure_ok=True
    for s in range(1,1<<t):
        vs=[v for v in range(t) if s>>v&1 and mult[v]]
        if len(vs)!=s.bit_count(): continue # only nonempty subsets of port-bearing vertices
        common=full
        for v in vs: common &= used[v]
        h=common.bit_count(); demand=sum(mult[v] for v in vs)
        md=min(d[v] for v in vs); bound=md
        cut=sum(d[v] for v in vs)-2*extcounts[s]
        if len(vs)%2:
            check(h<=cut,'Odd-set common-color cut bound'); bound=min(bound,cut); row['parity_bounds']+=1
        need=len(vs)-t//2
        if need>0:
            check(h*need<=extcounts[s],'Large-set common-color internal edge bound')
            bound=min(bound,extcounts[s]//need); row['large_subset_bounds']+=1
        check(h<=bound<=md,'Common-color upper bound')
        hall &= demand+h<=k; deg_ok &= demand+md<=k; structure_ok &= demand+bound<=k
        row['hall_subsets']+=1
    # Independent augmenting paths on the actual port/color incidence graph.
    owners={}
    def augment(i,seen):
        for a in range(k):
            if (used[ports[i]]>>a)&1 or a in seen: continue
            seen.add(a)
            if a not in owners or augment(owners[a],seen): owners[a]=i; return True
        return False
    match=all(augment(i,set()) for i in range(len(ports)))
    check(match==hall,'Hall vs explicit matching')
    check(not deg_ok or structure_ok,'Degree criterion implication')
    check(not structure_ok or match,'Structural criterion implication')
    # Disjoint palette bound, using actual exterior colors; the palette can be permuted.
    disjoint=len(set(col))<=D
    check(not disjoint or match,'Disjoint palette extension')
    row['degree_sufficient']+=deg_ok; row['structural_sufficient']+=structure_ok
    row['disjoint_palette_sufficient']+=disjoint
    qe=ext+[(v,t) for v in ports]
    if match:
        pc=[-1]*len(ports)
        for a,i in owners.items(): pc[i]=a
        check(verify_coloring(t+1,qe,k,list(col)+pc),'Explicit quotient color extension')
        row['fixed_color_extensions']+=1
    else:
        row['fixed_color_failures']+=1
        # Failure implies a nontrivial Hall obstruction with >=2 ports' vertices.
        bad=[]
        for s in range(1,1<<t):
            vs=[v for v in range(t) if s>>v&1]
            if any(mult[v]==0 for v in vs): continue
            common=full
            for v in vs: common &= used[v]
            if sum(mult[v] for v in vs)+common.bit_count()>k:
                check(len(vs)>=2 and all(d[v]>=D+sum(mult[w] for w in range(t) if w not in vs)+1 for v in vs),'Necessary Hall obstruction degree')
                bad.append(s)
        check(bool(bad),'Missing Hall obstruction')
        alt=checked_coloring(t+1,qe,k)
        row['exact_fallback_colorable' if alt is not None else 'exact_fallback_obstruction']+=1
        if alt is None: row['all_colorings_obstructed']+=1
    cyclic_deficiency(t,ext,mult,k,col,row)
    row['quotients']+=1
    return match


def inspect(n,es,k,row,expect_color=True):
    row['graphs']+=1
    if not k:return
    ec=counts(n,es)
    if any(e>k*(s.bit_count()//2) for s,e in enumerate(ec)): return
    row['nonoverfull']+=1
    d=degrees(n,es)
    for S in range(1,(1<<n)-1):
        s=S.bit_count()
        if s<3 or s%2==0 or ec[S]!=k*(s//2): continue
        row['proper_tight']+=1
        B=[v for v in range(n) if not S>>v&1]; t=len(B); ix={v:i for i,v in enumerate(B)}
        ext=[(ix[u],ix[v]) for u,v in es if u in ix and v in ix]
        mult=[d[v] for v in B]
        for u,v in ext: mult[u]-=1; mult[v]-=1
        D=sum(k-d[v] for v in range(n) if S>>v&1)
        check(sum(mult)+D==k,'Tight set deficiency')
        # Use minimum exterior palette, not an original coloring restriction.
        lo=max(degrees(t,ext),default=0); col=None
        for l in range(lo,k+1):
            col=checked_coloring(t,ext,l)
            if col is not None: break
        if col is None:
            # Noncolorable exterior is a separate obstruction, not a Hall failure.
            check(not expect_color,'Colorable graph has noncolorable exterior')
            continue
        pre=row['exact_fallback_obstruction']
        extend(t,ext,mult,k,col,row)
        if expect_color: check(row['exact_fallback_obstruction']==pre,'Colorable original gives quotient coloring')
        # Complete-graph cyclic upper bound: t-1 for even t, t for odd t (t=1 trivial).
        upper=0 if t<=1 else t-1 if t%2==0 else t
        check(l<=upper,'Exterior complete-graph palette bound')
        if D>=upper: check(l<=D,'Deficiency disjoint-palette condition')


def run():
    rows=[]
    for n,ms in enumerate(reps()):
        r=fresh(n)
        for m in ms:
            es=edges_of(n,m); inspect(n,es,max(degrees(n,es),default=0),r)
        rows.append(r); print('[STAR QUOTIENT] '+json.dumps(r),flush=True)
    p=petersen_minus_vertex(); u,v=p[0]
    gadget=sorted(p[1:]+[(a,b) for a,b in combinations(range(9,13),2) if (a,b)!=(9,10)]+[(u,9),(v,10)])
    bounds=[]
    for n,es in [(9,p),(10,p),(13,gadget)]:
        r=fresh(n); inspect(n,es,3,r,False); bounds.append(r)
        print('[STAR BOUNDARY] '+json.dumps(r),flush=True)
    # Exhaust every simple exterior on four vertices and port multiplicities 0..2.
    controls=fresh(5); pairs=list(combinations(range(4),2)); rejected=0
    for mask in range(64):
        ext=[e for i,e in enumerate(pairs) if mask>>i&1]
        for mult in product(range(3),repeat=4):
            qe=ext+[(v,4) for v,m in enumerate(mult) for _ in range(m)]
            k=max(degrees(5,qe),default=0); controls['graphs']+=1
            if not k or overfull_witness(5,qe,k) is not None: rejected+=1; continue
            controls['nonoverfull']+=1
            col=checked_coloring(4,ext,k)
            check(col is not None,'Four-vertex exterior must be colorable')
            extend(4,ext,mult,k,col,controls)
    print('[STAR CONTROLS] '+json.dumps(controls),flush=True)
    # Explicit control: fixed minimum palette fails, but changing one edge permits gluing.
    a=fresh(5); b=fresh(5)
    ext=[(0,2),(1,3)]; mult=[1,1,0,0]
    check(not extend(4,ext,mult,2,[0,0],a) and extend(4,ext,mult,2,[0,1],b),'Fixed coloring obstruction control')
    check(a['exact_fallback_colorable']==1,'Alternate coloring control')
    return rows,bounds,controls,rejected,[a,b]

if __name__=='__main__': run()
