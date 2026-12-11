"""R27: graph-only pruning by inclusion-minimal residual overfull witnesses.
All arithmetic exact. Verification is read-only and no input coloring is used.
"""
import json
from itertools import combinations
from critical_checks import ROOT, check, degrees
from oddset_checks import counts, matchings
from safe_matching_checks import constraints, optimum
from fractional_extraction_checks import largest_penalty, face_data
from overfull_checks import overfull_witness


def adjacency(n, edges):
    a=[0]*n
    for u,v in edges: a[u]|=1<<v; a[v]|=1<<u
    return a


def connected(a,s):
    if not s: return True
    seen=0; frontier=s&-s
    while frontier:
        bit=frontier&-frontier; frontier^=bit; seen|=bit
        frontier|=a[bit.bit_length()-1]&s&~seen
    return seen==s


def structural(n,edges,k,major,slack):
    """Necessary conditions on minimal bad odd sets, valid for all saturated matchings."""
    a=adjacency(n,edges); full=(1<<n)-1; l=k-1
    possible=[]; reasons=dict(capacity=0, saturation=0, pair_bound=0, separator=0)
    for s,t in slack.items():
        size=s.bit_count(); h=size//2
        if h<=t or size<=l:
            reasons['capacity']+=1; continue
        lower=max(0,((s&major).bit_count()-(n-size)+1)//2)
        if h-lower<=t:
            reasons['saturation']+=1; continue
        vs=[v for v in range(n) if s>>v&1]
        ds={v:(a[v]&s).bit_count() for v in vs}
        forced={v for v in vs if major>>v&1 and not a[v]&(full^s)}
        # Count distinct internal M edges incident with a pair. Two forced vertices
        # require two edges unless they are adjacent, in which case one suffices.
        if any(min(min(l,ds[u])+min(l,ds[v]),
                       ds[u]+ds[v]-bool(a[u]>>v&1)
                       -(int(u in forced)+int(v in forced)-int(u in forced and v in forced and bool(a[u]>>v&1))))<=l
               for u,v in combinations(vs,2)):
            reasons['pair_bound']+=1; continue
        if not connected(a,s) or any(not connected(a,s^(1<<v)) for v in vs):
            reasons['separator']+=1; continue
        possible.append((s,t))
    check(len(possible)+sum(reasons.values())==len(slack),'structural partition')
    # A retained candidate can imply another candidate by the R25 Lipschitz bound.
    # Preserve all R25 tight constraints separately to optimize on the same face.
    keep=[]; dominated=0
    for s,t in sorted(possible,key=lambda z:(z[1],z[0])):
        if any(t>=u+(s^b).bit_count()//2 for b,u in keep):
            dominated+=1; continue
        keep.append((s,t))
    check(len(keep)+dominated==len(possible),'candidate reduction')
    return possible,keep,reasons,dominated


def fresh(n):
    return dict(n=n,graphs=0,odd_sets=0,capacity=0,saturation=0,pair_bound=0,separator=0,
                candidates=0,dominated=0,retained=0,old_soft=0,new_soft=0,old_guarantee=0,new_guarantee=0,
                stronger=0,weaker=0,selected_safe=0,matching_checks=0,saturated=0,unsafe=0,
                minimal_witnesses=0,pair_checks=0,connectivity_checks=0,overlap_checks=0,
                odd_intersections=0,disjoint_pairs=0,packing_checks=0,dp_states=0)


def inspect(n,edges,k,row,exhaust=False,explicit=()):
    major,slack,old,_=constraints(n,edges,k)
    poss,kept,reasons,dom=structural(n,edges,k,major,slack)
    row['graphs']+=1; row['odd_sets']+=len(slack)
    for key,v in reasons.items(): row[key]+=v
    row['candidates']+=len(poss); row['dominated']+=dom; row['retained']+=len(kept)
    # Keep the previous tight-face constraints. A candidate tight constraint may
    # have been discarded by structural pruning; all tight equalities still hold
    # on the fractional face, independently of the safety criterion.
    new=sorted(set([(s,t) for s,t in old if t==0]+kept),key=lambda z:(z[1],z[0]))
    old_soft=sum(t>0 for s,t in old); new_soft=sum(t>0 for s,t in new)
    row['old_soft']+=old_soft; row['new_soft']+=new_soft
    oldM,_,oldbound,oldden,_=optimum(n,edges,major,old)
    M,pen,bound,den,states=optimum(n,edges,major,new)
    row['old_guarantee']+=oldbound<k*oldden; row['new_guarantee']+=bound<k*den
    row['stronger']+=bound*oldden<oldbound*den; row['weaker']+=bound*oldden>oldbound*den
    row['dp_states']+=states
    high,_,_,_=largest_penalty(n,edges,major,new)
    l=k-1; full=(1<<n)-1; possible={s for s,t in poss}
    def validate(M):
        row['matching_checks']+=1
        used=0
        for u,v in M:
            e=(1<<u)|(1<<v); check((u,v) in edges and not used&e,'not matching'); used|=e
        if major&used!=major: return False
        row['saturated']+=1
        H=[e for e in edges if e not in M]; a=adjacency(n,H); d=degrees(n,H); ec=counts(n,H)
        check(max(d,default=0)<=l,'residual degree')
        excess={s:ec[s]-l*(s.bit_count()//2) for s in slack}
        bad=[s for s in excess if excess[s]>0]
        check(bool(bad)==(overfull_witness(n,H,l) is not None),'direct residual density')
        check(bool(bad)==any(excess[s]>0 for s,t in kept),'structurally reduced equivalence')
        minimal=[]
        for s in sorted(bad,key=lambda s:(s.bit_count(),s)):
            if not any(s&b==b for b in minimal): minimal.append(s)
        row['unsafe']+=bool(bad); row['minimal_witnesses']+=len(minimal)
        for s in minimal:
            q=excess[s]; vs=[v for v in range(n) if s>>v&1]
            check(s in possible and s.bit_count()>=k,'minimal witness excluded')
            check(connected(a,s) and all(connected(a,s^(1<<v)) for v in vs),'minimal witness not biconnected')
            row['connectivity_checks']+=1
            for u,v in combinations(vs,2):
                pair=(1<<u)|(1<<v)
                cost=(a[u]&s).bit_count()+(a[v]&s).bit_count()-bool(a[u]>>v&1)
                check(cost==ec[s]-ec[s^pair] and cost>=l+q,'minimal witness pair inequality'); row['pair_checks']+=1
        for A,B in combinations(minimal,2):
            I=A&B; P=A&~B; Q=B&~A; U=A|B
            row['overlap_checks']+=1
            if not I: row['disjoint_pairs']+=1; continue
            if I.bit_count()%2:
                check(excess[I]<=0 and excess[U]>=excess[A]+excess[B]-excess[I],'odd overlap excess amplification')
                row['odd_intersections']+=1
            else:
                # For positive even overlap both differences are proper odd subsets.
                # Check the exact identity before rejecting the impossible case.
                di=sum(l-d[v] for v in range(n) if I>>v&1)
                r=full^U; between=ec[I|r]-ec[I]-ec[r]
                check(excess[P]+excess[Q]==excess[A]+excess[B]+di+between,'even overlap identity')
                raise RuntimeError('minimal overfull witnesses have nonempty even intersection')
        if n<3*k:
            check(not any(not(A&B or A&C or B&C) for A,B,C in combinations(minimal,3)),'three disjoint minimal witnesses')
            row['packing_checks']+=1
        return not bad
    safe=validate(M); row['selected_safe']+=safe
    check(not(bound<k*den) or safe,'weighted guarantee contradicted')
    if exhaust:
        for C in matchings(n,edges): validate(C)
    else:
        for C in {tuple(oldM),tuple(high)}-{tuple(M)}: validate(C)
    for C in explicit: validate(C)
    return dict(old_soft=old_soft,new_soft=new_soft,old_mean=[oldbound,k*oldden],new_mean=[bound,k*den],safe=bool(safe),matching=[list(e) for e in M])


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    rows=[]; examples=[]
    for n in range(2,9):
        row=fresh(n); pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]; k=max(degrees(n,edges),default=0)
            if n>=3*k or overfull_witness(n,edges,k) is not None: continue
            result=inspect(n,edges,k,row,n<=7)
            if not result['safe'] or (result['old_mean'][0]>=result['old_mean'][1] and result['new_mean'][0]<result['new_mean'][1]):
                examples.append(dict(n=n,k=k,mask=mask,**result))
        rows.append(row); print('[RESIDUAL WITNESS] '+json.dumps(row),flush=True)
    p=[(i,(i+1)%5) for i in range(5)]+[(i,5+i) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    boundary=fresh(9); result=inspect(9,sorted(tuple(sorted(e)) for e in p if 9 not in e),3,boundary,True)
    check(not result['safe'],'Petersen boundary')
    # Two K6 minus a perfect matching, with one edge subdivided on each
    # side by the SAME new vertex. Both seven-vertex sides are minimal
    # overfull at palette four, meeting at the common vertex. Add a
    # cross-edge between interiors to obtain a non-overfull k=5 graph.
    # Removing that single cross-edge produces the overlapping witnesses.
    overlap=[]
    for offset in (0,6):
        forbidden={(offset+i,offset+i+1) for i in (0,2,4)}|{(offset,offset+2)}
        overlap.extend(e for e in combinations(range(offset,offset+6),2) if e not in forbidden)
        overlap.extend([(offset,12),(offset+2,12)])
    cross=(1,7); G=sorted(overlap+[cross]); control=fresh(13)
    check(max(degrees(13,G))==5 and overfull_witness(13,G,5) is None,'overlap control premises')
    witness=inspect(13,G,5,control,explicit=[(cross,)])
    check(control['odd_intersections']>0 and control['selected_safe']==1,'odd-overlap control missing')
    # Directly verify the two prescribed minimal witnesses and their union.
    E=counts(13,overlap); A=63|(1<<12); B=(63<<6)|(1<<12); U=A|B
    check(E[A]-4*(A.bit_count()//2)==1 and E[B]-4*(B.bit_count()//2)==1 and E[U]-4*(U.bit_count()//2)==2,'overlap excess control')
    for S in (A,B):
        check(all(E[T]<=4*(T.bit_count()//2) for T in range(1,1<<13) if T!=S and T&S==T and T.bit_count()%2),'prescribed minimal witness')
    # Larger excess on a single minimal witness: K5 with a pendant edge.
    G2=list(combinations(range(5),2))+[(0,5)]; control2=fresh(6)
    check(overfull_witness(6,G2,5) is None,'excess-two control premise')
    witness2=inspect(6,G2,5,control2,explicit=[((0,5),)])
    check(control2['minimal_witnesses']>0 and control2['selected_safe']==1,'excess-two control missing')
    H2=list(combinations(range(5),2)); E2=counts(6,H2); d2=degrees(6,H2)
    check(E2[31]-4*2==2 and all(E2[T]<=4*(T.bit_count()//2) for T in range(1,31) if T.bit_count()%2),'excess-two minimal witness')
    # Exercise both uncrossing identities on arbitrary odd pairs, not only on
    # minimal witnesses (where a positive even intersection is impossible).
    identities=dict(odd=0,even=0)
    odd=[s for s in range(1,64) if s.bit_count()%2]
    q=lambda s:E2[s]-4*(s.bit_count()//2)
    between=lambda a,b:E2[a|b]-E2[a]-E2[b]
    for A,B in combinations(odd,2):
        I=A&B; P=A&~B; Q=B&~A; U=A|B
        if I.bit_count()%2:
            check(q(I)+q(U)==q(A)+q(B)+between(P,Q),'odd uncrossing identity'); identities['odd']+=1
        else:
            check(q(P)+q(Q)==q(A)+q(B)+sum(4-d2[v] for v in range(6) if I>>v&1)+between(I,63^U),'even uncrossing identity'); identities['even']+=1
    controls=[dict(kind='odd_overlap',edges=[list(e) for e in G],matching=[list(cross)],metrics=control,witness=witness),dict(kind='excess_two',edges=[list(e) for e in G2],matching=[[0,5]],metrics=control2,witness=witness2)]
    print('[RESIDUAL UNCROSSING] '+json.dumps(identities),flush=True)
    print('[RESIDUAL CONTROLS] '+json.dumps(controls),flush=True)
    print('[RESIDUAL BOUNDARY] '+json.dumps(boundary),flush=True)
    print('[RESIDUAL EXAMPLES] '+json.dumps(examples),flush=True)
    return dict(orders=rows,boundary=boundary,boundary_witness=result,examples=examples,controls=controls,uncrossing_identities=identities)

if __name__=='__main__': run()
