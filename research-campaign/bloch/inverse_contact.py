"""OpenAI Codex. Exclude pairs of nearly opposite minimizing contacts."""
from fractions import Fraction as Q

S=Q('.452085')
M=Q('1.769')
C=Q('.253')


def loss(t,v):
    assert 0<=t<1 and 0<=v<=1
    x=t*(1-v)/(1+t*t*v)
    return M*x*x/2+C*x**3/3


def check():
    from inverse_projection import CENTER,P0,bounds
    from inverse_second import bound
    assert __debug__ and bounds() and bound()<M and 2*P0<C and CENTER>P0
    t,v=Q(17,40),Q(39,40)
    assert (3-t*t)*t*t*v>1-3*t*t
    threshold=S-loss(t,v)
    assert threshold>Q('.45201275')
    print('excluded top',threshold,float(threshold))
    for a,b,goal in [('0.01','0','.451996'),('.3','.97','.45202'),('.2','.96','.452032')]:
        floor=S-loss(Q(a),Q(b))
        assert floor>Q(goal)
        print(a,b,float(floor))


if __name__=='__main__':
    check()
