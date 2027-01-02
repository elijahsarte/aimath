"""OpenAI Codex. Rational exponent checks for star_budget and star_budget_end."""
from fractions import Fraction as Q

def check():
    assert __debug__
    d=Q(1,1000)
    split=Q(1,10)
    # H=O(p^d), J=O(p^split) in small rows.
    norm=2*split-1
    slope=d+norm
    align=slope+split
    phase=4*d
    # Relative exponents after division by W or sqrt(W).
    real=max(phase+norm,split+align,split+2*d+slope,
             split+3*d-1,phase+2*split+d-2,
             phase+split+d-2+norm)
    imag=max(d+norm,split+align,split+2*d+slope,
             split+3*d-1,phase+2*split+d-2,phase+split+d-2)
    assert real<=phase-Q(3,5) and imag<=phase-Q(3,5)
    quadratic=d+max(2*split+slope,2*real,2*imag)
    assert max(real,imag+3*d,quadratic)<=9*d-Q(3,5)
    # Transport against eta+Delta/p after charging one p on each Delta term.
    transport=max(2*d,13*d-2,5*d-2,6*d)
    assert transport<=13*d
    costs={'Jensen':2*d-split,'root product':3*d-split,
           'alignment':align+d,'quadratic':quadratic,
           'small':9*d-Q(3,5),'slope loss':split+10*d-2,
           'fixed radius':14*d-1,'vanishing transport':13*d-split,
           'odd square':10*d-2*split,'saddle':10*d-1}
    assert max(costs.values())==-Q(87,1000)
    print(costs)

if __name__=='__main__':
    check()
