"""OpenAI Codex. Bound the v-curvature of a balanced sum with coherent phases."""
from inverse_bisect import Q,FILE,json,V,reprice
from inverse_quarter import LEVEL
from inverse_arc import interval_lower,envelope
from moving import I,J
from radial17 import upper_sqrt
from functools import lru_cache

R=Q('.59')
N=40
U=Q('.3')
B=Q('-.15')
XS=[Q(j,40) for j in range(14,18)]


def unit(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)


def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,b*c+a*d


def midpoint(i):
    return (i.a+i.b)/2,(i.b-i.a)/2


def enclosure(a,b,d,e):
    assert 0<a<b<=Q('.6') and 0<d<e<=1
    t=J(I(a,b))
    v=J(I(d,e),1)
    x=t*t
    w1=J(Q(1,2))-(1-v)*(1-x)/(4*(1+x*v))
    w2=(1+x)*(1-v)/(4*(1-x*v))
    w3=J(Q(1,2))-x*(1-v*v)/(2*(1-x*x*v*v))
    u=U+B*(v-V)
    h=2*t/(1+x*v*v)
    rows=[]
    tail=0
    m=(a+b)/2
    n=(d+e)/2
    z=unit(-m)
    phases=[((Q(1),Q(0)),Q(0)),(mul(z,z),2*(b-a)),
            (mul(z,unit(m*n)),(1-d)*(b-a)+b*(e-d))]
    for (p,delta),w,g in zip(phases,(w1,w2,w3),(-u,-u,h-u),strict=True):
        c=w.dd
        l=2*w.d*g.x+w.x*g.d
        f=w.x*g.x*g.x
        tail+=c.mag()/N**2+l.mag()/N+f.mag()
        rows.append((p,delta,midpoint(c),midpoint(l),midpoint(f)))
    values=[]
    powers=[p for p,*_ in rows]
    for k in range(2,N):
        X=Y=err=0
        for i,(p,delta,(c,dc),(l,dl),(f,df)) in enumerate(rows):
            powers[i]=mul(powers[i],p)
            r=c-k*k*f
            s=k*l
            if i==2 and k%2:
                r,s=-r,-s
            x,y=mul(powers[i],(r,s))
            X+=x
            Y+=y
            err+=dc+k*dl+k*k*df+k*delta*upper_sqrt(r*r+s*s)
        values.append(upper_sqrt(X*X+Y*Y)+err)
    return values,tail


@lru_cache(None)
def cap(a,b,d,e):
    values,tail=enclosure(a,b,d,e)
    out=[]
    for rho in map(Q,('.8','.82','.84','.86')):
        x=(R/rho)**2
        ss=sum(v*v*x**k/(k+1)**2 for k,v in enumerate(values[1:],3))
        ss+=tail**2*x**N*(N*N/(1-x)+2*N*x/(1-x)**2+x*(1+x)/(1-x)**3)
        budget=(1-rho**2)**-2-1
        out.append(values[0]*R**3/3+R*upper_sqrt(budget*ss))
    return min(out)


def split(a,b,n):
    return [(a+(b-a)*i/n,a+(b-a)*(i+1)/n) for i in range(n)]


def test(n,target=LEVEL):
    assert __debug__ and n>0 and V==Q(19,20) and LEVEL==Q(9,20)
    old=sum((json.loads(FILE.with_name('inverse_'+name+'.json').read_text())
              for name in ('arc','subarc')),[])
    prices=reprice([r for r in old if Q(r[0][0]) in XS],target)
    result=[]
    for a,b in zip(XS,XS[1:]):
        f=interval_lower(prices[a,V],prices[b,V],envelope((a,b,V,V),0),b-a)
        M=max(cap(x,y,d,e) for x,y in split(a,b,n) for d,e in split(V,Q(1),n))
        result.append(f-M*(1-V)**2/2)
        print(n,a,b,float(M),float(result[-1]),flush=True)
    return min(result)


if __name__=='__main__':
    assert __debug__
    for threshold in (Q('.4497'),LEVEL):
        assert test(2,threshold)>=threshold
    print('balanced moment cap passed',flush=True)
