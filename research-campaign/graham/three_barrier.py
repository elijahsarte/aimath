"""OpenAI Codex. Relay and simultaneous transfer arithmetic for three_barrier.md."""
from collections import Counter
from itertools import product

def check():
    counts=Counter()
    for v,w,m_direct in product('RSV','RSVW-',range(2)):
        if v!='V' and w=='V':continue
        # R,S distinct. V denotes a third site only when v='V'.
        # W is an unrelated site and '-' denotes no depletion.
        assert 2+(2+int(w!='R'))//2>=3
        inputs=Counter(['S','S',v])
        if not m_direct:
            if v=='R':
                inputs['R']+=1
            elif w!='R':
                inputs['S']+=1
        b=1+m_direct+sum((n+int(r!=w))//2 for r,n in inputs.items())
        assert b>=3
        counts['relay']+=1

    for x,i_far,j_far in product(range(2),repeat=3):
        z=1-x
        def lift(far):
            transfer=(1+1)//2
            x_input=transfer if far else (1+transfer)//2
            live=1 if far else (1+1)//2
            return (x_input+live)//2
        assert lift(i_far)==lift(j_far)==1
        # I+Z uses one X pair for I. Other two X pairs and possibly
        # one N pair through X must supply a pair on Z in T.
        vertical_at_x=x
        direct_z=2-vertical_at_x
        from_n=x
        cost_x=1+direct_z+vertical_at_x
        assert cost_x==3 and from_n<=1
        assert z+(x+vertical_at_x)//2+(direct_z+from_n)//2==2
        # Both outputs from I. When far, L=M=I.
        transfers=((3+1)//2+2 if i_far else 3*((1+1)//2)+1)
        assert transfers==4
        counts['stock']+=1
    assert counts=={'relay':26,'stock':8}
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
