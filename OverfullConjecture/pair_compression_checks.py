"""R36 exact pair identification and tight-exterior gluing; read-only."""
import json
from itertools import combinations, product
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts
from parity_completion_checks import mult_counts
from tight_block_packing_checks import saturation
from overfull_checks import verify_coloring
from cut_checks import petersen_minus_vertex


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull eligible pairs candidates adjacent parallel simple even_rows odd_rows size_rows global_guarantee size_guarantee improved valid invalid simple_valid simple_eligible colored noncolorable lifts tight tight_glues tight_parallel low_odd low_glues'.split(),0))


def identify(n,es,u,v):
    lab={w:i for i,w in enumerate(w for w in range(n) if w!=v)};lab[v]=lab[u]
    ix=[i for i,(a,b) in enumerate(es) if lab[a]!=lab[b]]
    return lab,[tuple(sorted((lab[es[i][0]],lab[es[i][1]]))) for i in ix],ix


def lift(n,es,k,u,v,qe,ix,col):
    check(verify_coloring(n-1,qe,k,col),'Quotient coloring')
    out=[-1]*len(es)
    for i,c in zip(ix,col,strict=True):out[i]=c
    if -1 in out:
        used={c for (a,b),c in zip(es,out) if c>=0 and (u in (a,b) or v in (a,b))};free=set(range(k))-used
        check(out.count(-1)==1 and bool(free),'Internal edge extension');out[out.index(-1)]=min(free)
    check(verify_coloring(n,es,k,out),'Lifted coloring');return out


def tight_glue(n,es,k,u,v):
    vs=[w for w in range(n) if w not in (u,v)];inside=[i for i,(a,b) in enumerate(es) if a in vs and b in vs]
    check(n%2==1 and len(inside)==k*(len(vs)//2),'Tight exterior')
    c=checked_coloring(n,[es[i] for i in inside],k)
    if c is None:return None
    missing=[set(range(k)) for _ in range(n)];out=[-1]*len(es)
    for i,color in zip(inside,c,strict=True):
        a,b=es[i];out[i]=color;missing[a].remove(color);missing[b].remove(color)
    check(all(sum(color in missing[w] for w in vs)==1 for color in range(k)),'Unique missing vertex')
    used=set();internal=[]
    for i,(a,b) in enumerate(es):
        if out[i]>=0:continue
        if a in (u,v) and b in (u,v):internal.append(i);continue
        w=b if a in (u,v) else a;check(bool(missing[w]),'Port deficit');color=min(missing[w]);missing[w].remove(color)
        check(color not in used,'Distinct ports');used.add(color);out[i]=color
    if internal:
        check(len(internal)==1 and len(used)<k,'Free internal color');out[internal[0]]=min(set(range(k))-used)
    check(verify_coloring(n,es,k,out),'Tight gluing');return out


def inspect(n,es,k,r,expect=True,detail=None):
    r['graphs']+=1
    if not k:return
    d=degrees(n,es);ec=counts(n,es);allmask=(1<<n)-1
    check(max(d,default=0)<=k,'Degree cap')
    if any(e>k*(s.bit_count()//2) for s,e in enumerate(ec)):return
    r['nonoverfull']+=1;r['eligible']+=int(n<3*k)
    a=[k-z for z in d];D=sum(a);em=set(es);ds=[0]*(1<<n)
    for s in range(1,1<<n):
        w=(s&-s).bit_length()-1;ds[s]=ds[s^(1<<w)]+a[w]
    low=[v for v in range(n) if a[v]];low_pair=None
    if n%2 and len(low)<=2:
        check(D>=k and bool(low),'Odd deficiency')
        if len(low)==1:
            check(a[low[0]]==k and d[low[0]]==0,'Single deficiency isolated')
            c=checked_coloring(n,es,k);check((c is not None)==expect,'Single deficiency color');r['low_glues']+=int(c is not None)
        else:
            u,v=low;m=(1<<u)|(1<<v)
            check(D==k and (u,v) not in em and ec[allmask^m]==k*((n-2)//2),'Two deficient odd exterior');low_pair=(u,v)
        r['low_odd']+=1
    for u,v in combinations(range(n),2):
        r['pairs']+=1;eps=int((u,v) in em);loss=d[u]+d[v]-eps;m=(1<<u)|(1<<v)
        tight=n%2==1 and ec[allmask^m]==k*((n-2)//2)
        if n%2:
            t=(D-k)//2;check(loss>=k-t and tight==(loss==k-t),'Odd pair loss identity')
        if loss>k:
            check(not tight,'Tight pair budget');continue
        r['candidates']+=1;r['adjacent']+=eps
        lab,qe,ix=identify(n,es,u,v);qd=degrees(n-1,qe)
        check(qd[lab[u]]==loss-eps and max(qd,default=0)<=k,'Identified degree')
        simple=len(qe)==len(set(qe));r['simple' if simple else 'parallel']+=1
        qc=mult_counts(n-1,qe);bad=[];ap=a[u]+a[v]
        global_ok=2*ap-D+k*(n%2)>=2*k-2*eps;size_ok=True
        for size in range(2,n+1,2):
            b=n-size;fmin=max(0,k*(b%2),b*(k-b+1));lower=2*ap-D+fmin
            cap=(size-2)*(size-3)//2+min(loss-eps,2*(size-2))
            upper=min(cap,(k*size-ap)//2-eps,(k*size-lower)//2-eps)
            if simple:upper=min(upper,(size-1)*(size-2)//2)
            size_ok &= upper<=k*((size-2)//2);r['size_rows']+=1
        for s in range(1,1<<(n-1)):
            if not s.bit_count()%2:continue
            A=sum(1<<w for w in range(n) if s>>lab[w]&1);contains=bool(A&m)
            check((A&m==m if contains else A&m==0) and qc[s]==ec[A]-(eps if contains else 0),'Identified edge count');r['odd_rows']+=1
            violation=False
            if contains:
                r['even_rows']+=1;B=allmask^A;fA=k*A.bit_count()-2*ec[A];fB=k*B.bit_count()-2*ec[B]
                check(fA==fB+2*ds[A]-D and fB>=max(0,k*(B.bit_count()%2),B.bit_count()*(k-B.bit_count()+1)),'Complement identity')
                violation=fA<2*k-2*eps
                if violation:bad.append(s)
            check((qc[s]>k*(s.bit_count()//2))==violation,'Exact obstruction')
        valid=not bad;r['valid' if valid else 'invalid']+=1
        check(not global_ok or size_ok,'Size certificate subsumes global');check(not size_ok or valid,'Size certificate failed')
        r['global_guarantee']+=int(global_ok);r['size_guarantee']+=int(size_ok);r['improved']+=int(size_ok and not global_ok)
        r['simple_valid']+=int(simple and valid);r['simple_eligible']+=int(simple and valid and n-1<3*k)
        if valid:
            col=checked_coloring(n-1,qe,k)
            if col is not None:
                lift(n,es,k,u,v,qe,ix,col);r['colored']+=1;r['lifts']+=1
            else:
                r['noncolorable']+=1;check(not(simple and n-1<3*k),'Simple eligible quotient counterexample')
        if tight:
            r['tight']+=1;r['tight_parallel']+=int(not simple)
            col=tight_glue(n,es,k,u,v);check((col is not None)==expect,'Tight exterior colorability');r['tight_glues']+=int(col is not None)
            if low_pair==(u,v):r['low_glues']+=int(col is not None)
        if detail is not None and (u,v)==tuple(detail['pair']):
            detail.update(simple=simple,valid=valid,global_guarantee=global_ok,size_guarantee=size_ok,tight=tight,quotient=[list(e) for e in qe],bad=bad)
            if tight:detail['coloring']=tight_glue(n,es,k,u,v)


def critical_profiles():
    # Abstract necessary constraints from R09 even-support endpoint inequality.
    r=dict(vectors=0,even_vectors=0,feasible=0,three=0,four=0,allowed_edges=0,disjoint_checks=0)
    for size in range(1,7):
        for a in product(range(1,6),repeat=size):
            r['vectors']+=1;D=sum(a)
            if D%2:continue
            r['even_vectors']+=1
            if any(2*(x+1)>D for x in a):continue
            r['feasible']+=1;check(size>=3 and D>=4 and (size!=3 or D>=6),'Even critical deficiency floor')
            allowed=[(i,j) for i,j in combinations(range(size),2) if 2*(a[i]+a[j]+1)<=D];r['allowed_edges']+=len(allowed)
            if size==3:check(not allowed,'Three deficient vertices independent');r['three']+=1
            if size==4:
                r['four']+=1
                for e,f in combinations(allowed,2):check(bool(set(e)&set(f)),'Four deficiency disjoint edges');r['disjoint_checks']+=1
    return r


def run():
    rows=[];satrows=[]
    for n,ms in enumerate(reps()):
        r=fresh(n);sr=fresh(n)
        for mask in ms:
            es=edges_of(n,mask);d=degrees(n,es);k=max(d,default=0);inspect(n,es,k,r)
            if k:
                ec=counts(n,es)
                if all(e<=k*(s.bit_count()//2) for s,e in enumerate(ec)):
                    h,_,_=saturation(n,k,es,ec,d);inspect(n,h,k,sr)
        rows.append(r);satrows.append(sr);print('[PAIR COMPRESSION] '+json.dumps(r),flush=True);print('[PAIR SATURATED] '+json.dumps(sr),flush=True)
    controls=[]
    for name,missing,ports in [('simple',[(0,1),(2,3),(4,5)],[(0,7),(1,7),(2,7),(3,8),(4,8),(5,8)]),('parallel',[(0,1),(0,2),(3,4)],[(0,7),(1,7),(3,7),(0,8),(2,8),(4,8)])]:
        es=sorted(set(combinations(range(7),2))-set(missing))+ports;r=fresh(9);detail=dict(name=name,pair=[7,8]);inspect(9,es,6,r,detail=detail)
        check(detail['tight'] and detail['valid'] and detail['simple']==(name=='simple') and detail['coloring'] is not None,'Larger tight control');controls.append(dict(edges=[list(e) for e in es],k=6,metrics=r,detail=detail))
    es=[(0,1),(1,2),(3,4)];r=fresh(5);detail=dict(name='adjacent',pair=[3,4]);inspect(5,es,2,r,detail=detail)
    check(detail['tight'] and detail['valid'] and detail['coloring'] is not None,'Adjacent tight control');controls.append(dict(edges=[list(e) for e in es],k=2,metrics=r,detail=detail))
    boundary=fresh(9);inspect(9,petersen_minus_vertex(),3,boundary,expect=False);check(boundary['tight']==0,'Petersen boundary')
    profiles=critical_profiles();print('[PAIR CONTROLS] '+json.dumps(controls),flush=True);print('[PAIR BOUNDARY] '+json.dumps(boundary),flush=True);print('[PAIR CRITICAL PROFILES] '+json.dumps(profiles),flush=True)
    return dict(orders=rows,saturated=satrows,controls=controls,boundary=boundary,profiles=profiles)

if __name__=='__main__':run()
