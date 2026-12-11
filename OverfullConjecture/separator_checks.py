"""R17: exact two-vertex separator palette spectra and parity. Read-only."""
import json
from itertools import combinations
from critical_checks import ROOT, check, degrees, checked_coloring, witnesses, connected_support
from cut_checks import petersen_minus_vertex
from overfull_checks import verify_coloring


def spectrum(n, edges, k, x, y):
    """All attainable terminal overlap counts, with one witness each.
    Search modulo global color permutations; stop only if all cardinality-
    possible overlaps have been found. Fixed edge order, first-use symmetry.
    """
    d=degrees(n,edges); lo=max(0,d[x]+d[y]-k); hi=min(d[x],d[y])
    order=sorted(range(len(edges)),key=lambda i:(-sum(d[v] for v in edges[i]),i))
    used=[0]*n; colors=[-1]*len(edges); out={}
    def visit(j,p):
        if len(out)==hi-lo+1: return
        if j==len(order):
            t=(used[x]&used[y]).bit_count()
            out.setdefault(t,tuple(colors)); return
        i=order[j]; u,v=edges[i]
        opts=((1<<min(k,p+1))-1)&~(used[u]|used[v])
        while opts:
            b=opts&-opts; opts^=b; c=b.bit_length()-1
            used[u]|=b; used[v]|=b; colors[i]=c
            visit(j+1,max(p,c+1))
            used[u]^=b; used[v]^=b
            if len(out)==hi-lo+1: break
    visit(0,0)
    for t,c in out.items():
        check(verify_coloring(n,edges,k,c),'Invalid spectrum coloring')
        a,b=terminal_sets(edges,c,x,y)
        check(len(a&b)==t,'Wrong spectrum overlap')
    return out


def terminal_sets(edges,c,x,y):
    return ({z for e,z in zip(edges,c) if x in e},{z for e,z in zip(edges,c) if y in e})


def palette_glue(k,A,B):
    """Independent bipartite matching, with augmenting paths."""
    ax,ay=A; bx,by=B; owner={}
    def augment(b,seen):
        for a in range(k):
            if a in seen or (a in ax and b in bx) or (a in ay and b in by): continue
            seen.add(a)
            if a not in owner or augment(owner[a],seen):
                owner[a]=b; return True
        return False
    for b in range(k):
        if not augment(b,set()): return None
    return {b:a for a,b in owner.items()}


def criterion(k,ax,ay,bx,by,t,u):
    return ax+bx<=k and ay+by<=k and ax+ay-k<=t-u<=k-bx-by


def parity_bound(n,edges,k,x,y,interior,c):
    d=degrees(n,edges); r=sum(k-d[v] for v in interior)
    a,b=terminal_sets(edges,c,x,y); t=len(a&b)
    # Each color has an even total number of incidences. Count actual violations.
    used=[set() for _ in range(n)]
    for (v,w),z in zip(edges,c): used[v].add(z); used[w].add(z)
    bad=0
    for z in range(k):
        miss=sum(z not in used[v] for v in interior)
        check((miss+int(z in a)+int(z in b)-len(interior))%2==0,'Incidence parity failed')
        bad+=miss%2
    predicted=len(a)+len(b)-2*t if len(interior)%2==0 else k-len(a)-len(b)+2*t
    check(bad==predicted and bad<=r and (r-bad)%2==0,'Deficiency parity bound failed')
    return r


def components(vertices,edges):
    rem=set(vertices); out=[]
    while rem:
        seen={min(rem)}
        while True:
            more=seen|{v for e in edges for u,v in (e,e[::-1]) if u in seen and v in rem}
            if more==seen: break
            seen=more
        rem-=seen; out.append(seen)
    return out


def fresh(n):
    return dict(n=n,**dict.fromkeys(('graphs','critical','separations','spectrum_witnesses','overlap_pairs','compatible_pairs','parity_checks','universal_degree_glues','saturated_interiors','saturated_same_parity','saturated_opposite_parity','critical_separations','critical_nonoverfull_separations'),0))


def analyze(n,edges,k,critical,row):
    d=degrees(n,edges); support={v for v in range(n) if d[v]}; row['graphs']+=1; row['critical']+=critical
    overfull=bool(witnesses(n,edges,k)) if critical else False
    for x,y in combinations(sorted(support),2):
        comps=components(support-{x,y},edges)
        if len(comps)<2: continue
        for mask in range(1<<(len(comps)-1)):
            I=set(comps[0]); I.update(v for j,C in enumerate(comps[1:]) if mask>>j&1 for v in C)
            J=support-{x,y}-I
            if not J: continue
            for xy_to_a in (True,False) if (x,y) in edges else (True,):
                A=[e for e in edges if set(e)<=I|{x,y} and (e!=(x,y) or xy_to_a)]
                B=[e for e in edges if e not in A]
                check(all(set(e)<=J|{x,y} for e in B) and A and B,'Bad separation')
                da,db=degrees(n,A),degrees(n,B); ax,ay,bx,by=da[x],da[y],db[x],db[y]
                SA,SB=spectrum(n,A,k,x,y),spectrum(n,B,k,x,y)
                check(SA and SB,'Proper side not colorable')
                row['separations']+=1; row['critical_separations']+=critical
                row['critical_nonoverfull_separations']+=critical and not overfull
                row['spectrum_witnesses']+=len(SA)+len(SB)
                ra=sum(k-d[v] for v in I); rb=sum(k-d[v] for v in J)
                for E,S,L,r in ((A,SA,I,ra),(B,SB,J,rb)):
                    for c in S.values():
                        check(parity_bound(n,E,k,x,y,L,c)==r,'Interior degree mismatch')
                        row['parity_checks']+=1
                universal=(min(bx,by)<=max(0,k-ax-ay) and min(ax,ay)<=max(0,k-bx-by))
                row['universal_degree_glues']+=universal
                good=0
                for t,ca in SA.items():
                    for u,cb in SB.items():
                        p=palette_glue(k,terminal_sets(A,ca,x,y),terminal_sets(B,cb,x,y))
                        ok=criterion(k,ax,ay,bx,by,t,u)
                        check((p is not None)==ok,'Hall criterion disagrees with matching')
                        check(not universal or ok,'Universal degree criterion failed')
                        row['overlap_pairs']+=1
                        if ok:
                            check(verify_coloring(n,A+B,k,ca+tuple(p[z] for z in cb)),'Invalid separator glue')
                            good+=1
                row['compatible_pairs']+=good
                check(bool(good)!=critical,'Spectrum completeness or critical classification failed')
                if ra==rb==0:
                    row['saturated_interiors']+=1
                    if len(I)%2==len(J)%2:
                        row['saturated_same_parity']+=1
                        check(good,'Saturated same-parity interiors cannot glue')
                    else:
                        row['saturated_opposite_parity']+=1
                        if critical:
                            check(overfull,'Nonoverfull critical saturated separator')


def hall_sweep():
    count=0
    # Test all four-type count profiles, including incompatible terminal degrees.
    for k in range(1,6):
        profiles=[]
        for a in range(k+1):
            for b in range(k+1):
                for t in range(max(0,a+b-k),min(a,b)+1):
                    profiles.append((a,b,t,(set(range(a)),set(range(t))|set(range(a,a+b-t)))))
        for a,b,t,A in profiles:
            for c,d,u,B in profiles:
                check((palette_glue(k,A,B) is not None)==criterion(k,a,b,c,d,t,u),'Abstract Hall sweep mismatch')
                count+=1
    return count


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    rows=[]
    for n in range(9):
        row=fresh(n); pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            es=[e for i,e in enumerate(pairs) if mask>>i&1]; d=degrees(n,es); k=max(d,default=0)
            if k<2 or not connected_support(n,es,d): continue
            if witnesses(n,es,k):
                if not all(checked_coloring(n,es[:i]+es[i+1:],k) is not None for i in range(len(es))): continue
                analyze(n,es,k,True,row)
            elif n<=6:
                check(checked_coloring(n,es,k) is not None,'Control uncolorable'); analyze(n,es,k,False,row)
        rows.append(row); print('[SEPARATOR] '+json.dumps(row),flush=True)
    es=petersen_minus_vertex(); u,v=es[0]
    gadget=sorted(es[1:]+[e for e in combinations(range(9,13),2) if e!=(9,10)]+[(u,9),(v,10)])
    extras=[]
    for n,E in ((9,es),(13,gadget)):
        check(not witnesses(n,E,3) and checked_coloring(n,E,3) is None,'Boundary classification')
        check(all(checked_coloring(n,E[:i]+E[i+1:],3) is not None for i in range(len(E))),'Boundary not critical')
        row=fresh(n); analyze(n,E,3,True,row); extras.append(row); print('[SEPARATOR BOUNDARY] '+json.dumps(row),flush=True)
    count=hall_sweep(); print('[HALL] '+str(count),flush=True)
    return rows,extras,count

if __name__=='__main__': run()
