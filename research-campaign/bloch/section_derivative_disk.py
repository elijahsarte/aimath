"""OpenAI Codex. Coupled value/derivative disk at each shifted sample arc."""
from section_double_zero import Q, samples, bounds, RAISED, WITNESS, test
from mirrored_shift import rows_from_reflection, s
from rotated28 import I


def cap(lo,hi,b):
    S = s.S
    d = s.A0[1]
    assert s.A0[0]==0 and d>0
    a=1-b*b
    H=I(S*S+d*d+2*S*d*lo,S*S+d*d+2*S*d*hi)
    v=H/(b*b)
    assert 0<v.a<=v.b<1
    K=S*S/(a*b*(1-a*a))
    T=b*(1+(S*S-d*d)/H)/S
    Y=4*b*b*d*d*(1-I(lo,hi)*I(lo,hi))/(H*H)
    A=(1-a*a*v*v)/((1-v)*v)
    P=a*T
    L=S/(a*K)-(1+a*a)*T+2*a*(1+v)/v
    C=P+(v*v-a*a)/((1-v)*v)
    D=A*A-4*a*a/v
    assert A.a>0 and D.a>0
    return (K*(C+((A+P)*L*L+Y*(1+a*a)*((A-P)*(1+a*a)-2*a*L))/(4*D))).b


def refined(rows):
    limits=bounds(rows)
    out=[]
    for i,(c,width,y) in enumerate(limits):
        z=limits[(i+1)%len(rows)][2]
        b=Q(round(82+6*max(y,z)),100)
        out.append((min(c,cap(min(y,z),max(y,z),b)),width,y))
    return out


LIFT=Q('.448602318309')
OFFSET=Q('.05365573562691')


def verify():
    assert __debug__
    rows=rows_from_reflection(samples())
    limits=refined(rows)
    target=WITNESS[0]
    assert len(rows)==len(limits)==508
    assert LIFT>RAISED>target
    assert all(c>target and 0<w<1 for c,w,_ in limits)
    assert all(m>=0 for _,row in rows for _,m in row)
    assert test(rows,limits,target,LIFT,OFFSET)
    print(len(rows),'arcs at target, antipodal threshold, center offset',
          target,LIFT,OFFSET,flush=True)


if __name__=='__main__':
    verify()
