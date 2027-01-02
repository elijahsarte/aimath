"""OpenAI Codex. A single anchor for a rectangle incident to both antipodal edges."""
from inverse_hermite import fourth_cap, P0, P1, Q
from angular_sections import R, records, reprice, point_lower52
from section_derivative_disk import LIFT
from curvature import sharp_cap


def vertical_factor(a):
    assert 0<a<=Q('.1')
    x=a*a
    return 2*P0/(1-x)**3 + P1*a*(4/(1-x*x)+2) + 2*sharp_cap()


def gain(a,d,anchor,threshold):
    assert 0<=d<1
    return ((anchor-threshold)/a**2-fourth_cap(a,d,d)*a*a/24
            -vertical_factor(a)*(1-d)**2/2)


if __name__=='__main__':
    assert __debug__
    plain,conditional=records()
    for d in map(Q,('.9','.949995','.9749925','.98749125','.974995')):
        points=sorted(a for a,v in set(plain)|set(conditional) if v==d and 0<a<=Q('.1'))
        for a in points[::-1]:
            base=point_lower52(plain[a,d],R) if (a,d) in plain else Q(-1)
            anchor=reprice((a,d),base,conditional.get((a,d)),LIFT,Q(2))
            g=gain(a,d,anchor,LIFT)
            print(*(str(x) for x in (a,d)),float(anchor),float(g),flush=True)
            if g>=0:
                break
