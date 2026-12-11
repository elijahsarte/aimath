"""R40 exact finite controls for fourth-batch proof candidates, read-only.
These checks are not a substitute for Lean or for missing graph-level lemmas.
"""
from itertools import product, combinations
from fractions import Fraction
from critical_checks import check, degrees, checked_coloring
from oddset_checks import matchings, counts


def run():
    stats = dict(tight_subtraction=0, block_order=0, complement_incidence=0,
                 reserve=0, split=0, port_budget=0, mixed_cuts=0, orientation=0,
                 four_odd=0, balanced_signs=0, compression=0, exterior=0,
                 critical_even=0, critical_odd=0, critical_three=0, missing=0,
                 missing_budget=0, exposure=0, conditional=0, union=0,
                 paired_arithmetic=0, paired_cuts=0, graphs=0, disjoint_pairs=0,
                 graph_degree_rows=0, graph_density_rows=0, graph_lifts=0)
    def ck(key, condition):
        check(condition, 'R40 '+key); stats[key]+=1
    # Exact integer controls, including boundary equalities and zero values.
    for k,p,q,x in product(range(1,7),range(1,8),range(1,8),range(4)):
        if p>=k and q>=k and 2*k==p+q+2*x:
            ck('tight_subtraction',p==q==k and x==0)
    for k,s,t,o in product(range(1,9),range(1,13),range(1,13),range(3,8)):
        if min(s,t)>=k+1+k%2:
            ck('block_order',s+t+o>=2*(k+1+k%2)+3)
    for i,b,z,c in product(range(8),repeat=4):
        if i<=c:
            ck('complement_incidence',2*i+b<=min(2*(i+b+z),i+b+z+c))
    for L,p,d,x,y,z in product(range(4),repeat=6):
        if x<=L and y<=p and z<=d:
            ck('reserve',x+y+z<=L+p+d)
    for x,y in product(range(12),repeat=2):
        a=x+y; b=x-y
        ck('split',2*x==a+b and 2*y==a-b and x+y==a)
    for k,D in product(range(16),range(32)):
        if D%2==0 and 2*k-2<=D<=2*k:
            m=k-D//2
            ck('port_budget',0<=m<=1 and D+2*m==2*k and D//2+m==k)
    for k,cut in product(range(10),range(15)):
        for b in range(-cut,cut+1):
            ck('mixed_cuts',min(k+cut-b,k+cut+b)>=k)
    for a,b in product(range(20),repeat=2):
        ck('orientation',abs(a-b)<=a+b)
    for c,b in product(range(16),range(-2,3)):
        if c%2==b%2 and (c or b==0):
            ck('four_odd',abs(b)<=c)
    for p,q,P,Q in product(range(9),repeat=4):
        if p+P==q+Q:
            ck('balanced_signs',abs(p-q)<=min(p+q,P+Q))
    for k,a,q,eps in product(range(9),range(2,15,2),range(22),range(2)):
        m=q+eps
        ck('compression',(q<=k*((a-1)//2))==(2*m+2*k<=k*a+2*eps))
    for k,h,L,t in product(range(1,8),range(1,8),range(12),range(12)):
        m=k*(h+1)-t; s=m-L
        if s>=0 and L+t>=k:
            ck('exterior',s<=k*h and (L+t!=k or s==k*h))
    for a,b in product(range(12),repeat=2):
        D=a+b
        ck('critical_even',not (2*(a+1)<=D and 2*(b+1)<=D))
    for k,t,a,b in product(range(1,10),range(8),range(10),range(10)):
        if a+b+2<=k:
            ck('critical_odd',k+2*t-a-b>=2*(t+1))
        c=k+2*t-a-b
        if c>=0 and a+b<=k+t-1:
            ck('critical_three',c>=t+1)
    for m in range(1,40,2):
        s=m//2
        ck('missing',m==1+2*s and (not (m>1 and s<=1) or m==3))
    for h in range(5):
        for a in product(range(h+1),repeat=4):
            X=[h-v for v in a]; m=sum(a); s=4*h-m
            ck('missing_budget',sum(X)==s)
    for k,W,a in product(range(1,9),range(1,17),range(1,9)):
        if W*a%k==0:
            ck('exposure',W*a//k>0)
    for L,t,X in product(range(8),repeat=3):
        if L<=t<X:
            ck('conditional',0<t+1-L<=X-L)
    for base,excess,bad,cost in product(range(8),repeat=4):
        if bad*cost<=excess:
            ck('conditional',bad*cost<=base+excess-base)
    # Exhaust finite row events with exact rational weights and a true union.
    for w in product(range(3),repeat=3):
        W=sum(w)
        if not W: continue
        for rows in product(range(8),repeat=2):
            bad=[sum(w[i] for i in range(3) if row>>i&1) for row in rows]
            union=sum(w[i] for i in range(3) if any(row>>i&1 for row in rows))
            ck('union',union<=sum(bad) and (sum(Fraction(b,W) for b in bad)>=1 or union<W))
    for k in range(2,10):
        for d in range(k+1):
            a=k-d
            for b in range(min(2,a)+1):
                r=d-(2-b)
                if r>=0: ck('paired_arithmetic',r+a-b==k-2)
        for h in range(9):
            for m in range(k*h+1):
                t=k*h-m
                for a,b in product(range(h+1),repeat=2):
                    X=h-a; Y=h-b
                    ck('paired_arithmetic',(m<=(k-2)*h+a+b)==(X+Y<=t) and (X+Y>t or max(X,Y)<=t))
    for h,a,b,B in product(range(7),range(7),range(7),range(3)):
        c=2*(2*h+1)-2*(a+b)-B
        if a<=h and b<=h and c>=0:
            ck('paired_cuts',2*((h-a)+(h-b))+2==c+B)
            for C in range(c,c+3):
                t=max(0,(C+B-1)//2)
                if C+B<=2*t+2: ck('paired_cuts',2*h-a-b<=t)
    # All labeled graphs through order five; every pair of disjoint actual
    # matchings at fixed palette max(2, Delta), independently count all sets.
    for n in range(6):
        possible=list(combinations(range(n),2))
        for mask in range(1<<len(possible)):
            E={e for i,e in enumerate(possible) if mask>>i&1}
            d=degrees(n,E); k=max(2,max(d,default=0)); ec=counts(n,E)
            if any(ec[S]>k*(S.bit_count()//2) for S in range(1<<n)): continue
            stats['graphs']+=1
            Ms=[set(M) for M in matchings(n,sorted(E))]
            for i,M in enumerate(Ms):
                for N in Ms[i:]:
                    if M&N: continue
                    R=E-M-N; A=E-M; B=E-N
                    ck('disjoint_pairs',R==E-(M|N))
                    r=degrees(n,R); dm=degrees(n,M); dn=degrees(n,N)
                    for v in range(n): ck('graph_degree_rows',r[v]+dm[v]+dn[v]==d[v])
                    rc=counts(n,R); ac=counts(n,A); bc=counts(n,B)
                    mc=counts(n,M); nc=counts(n,N)
                    joint=True
                    for S in range(1<<n):
                        h=S.bit_count()//2; X=h-mc[S]; Y=h-nc[S]; t=k*h-ec[S]
                        safe=rc[S]<=(k-2)*h
                        ck('graph_density_rows',rc[S]+mc[S]+nc[S]==ec[S] and X>=0 and Y>=0 and safe==(X+Y<=t) and (not safe or max(ac[S],bc[S])<=(k-1)*h))
                        joint &= safe
                    if joint and max(r,default=0)<=k-2:
                        c=checked_coloring(n,sorted(R),k-2)
                        check(c is not None,'R40 low palette residual')
                        colors=dict(zip(sorted(R),c)); colors.update({e:k-2 for e in M}); colors.update({e:k-1 for e in N})
                        ck('graph_lifts',set(colors)==E and all(colors[e]!=colors[f] for e,f in combinations(E,2) if set(e)&set(f)))
    return stats

if __name__=='__main__':
    import json
    print(json.dumps(run(),sort_keys=True))
