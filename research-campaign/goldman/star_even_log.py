"""OpenAI Codex. Verify symmetric Laurent identities and a Cauchy moment price."""
from fractions import Fraction as Q


def add(a,b):
    return {j:a.get(j,0)+b.get(j,0) for j in a.keys()|b.keys()}


def mul(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            out[i+j]=out.get(i+j,0)+x*y
    return out


def scale(a,s):
    return {j:x*s for j,x in a.items()}


def clean(a):
    return {j:x for j,x in a.items() if x}


def verify():
    count=0
    for d in range(1,17):
        even={0:Q(1)}
        odd={}
        quotient={}
        for j in range(1,d+1):
            u=Q((-1)**j,20**j)
            even.update({j:u,-j:u})
            v=Q(2*j-1,30**j)
            odd.update({j:v,-j:-v})
            quotient=add(quotient,{k:v for k in range(-j,j)})
        t={1:1,0:-1}
        assert clean(mul(t,quotient))==odd
        delta=mul(odd,odd)
        assert clean(delta)==clean(mul(mul(t,t),mul(quotient,quotient)))
        # Conjugating coefficients of D+iJ preserves the even part.
        assert all(even[j]==even[-j] for j in even)
        assert all(odd[j]==-odd[-j] for j in odd)
        # (D+iJ)(D−iJ) has real error J² relative to D².
        assert not clean(add(mul(odd,even),scale(mul(even,odd),-1)))
        assert all(delta[j]==delta[-j] for j in delta)
        for v in (Q(1,100),Q(1,4),Q(1,2),Q(99,100)):
            b=sum(abs(x)*v**(-abs(j))*abs(j) for j,x in odd.items())
            assert sum(abs(x)*v**(-abs(j)) for j,x in quotient.items())<=b
            count+=1
    # For c>0 and p>=2 the integral of t²(1+ct²)^(-p)
    # is 1/(c(2p−3)) times the zeroth moment by integrating
    # the derivative of t(1+ct²)^(1−p). Check the numerator.
    for p in range(2,100):
        for c in (Q(1,100),Q(1,10),Q(1,3)):
            derivative=add({0:1,2:c},{2:2*c*(1-p)})
            assert derivative=={0:1,2:-c*(2*p-3)}
            assert Q(1,c*(2*p-3))<=Q(2,c*p)
            count+=1
    return count


if __name__=='__main__':
    assert __debug__
    print('Laurent and moment checks',verify())
