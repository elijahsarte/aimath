"""OpenAI Codex. Exact algebra checks for centroid_sign.md."""

from fractions import Fraction as Q


def verify():
    systems = tails = 0
    for p in range(3, 25):
        for k in range(1, p):
            theta = Q(p-k, p+k)
            # Expand -z^2(1-z)/(1+theta*z) beyond degree two.
            for j in range(3, 12):
                assert -(-theta)**(j-2)+(-theta)**(j-3) == (1+theta)*(-theta)**(j-3)
                tails += 1
            for n in (p+1, 2*p, p*p):
                weights = [Q(2*n*(n+p), n*n-x*x) for x in (k, p)]
                prob = [Q(1, 3), Q(2, 3)]
                sine = [Q(k, p), -Q(k, 2*p)]
                I = sum(v/B for v, B in zip(prob, weights))
                for l, C in [(Q(1, p), Q(-2, 3)), (Q(-k, n), Q(p, n))]:
                    direct = sum(v*B*(s-l+C/B)**2 for v, B, s in zip(prob, weights, sine))
                    split = (l-C*I)**2/I + sum(
                        v*B*(s-l+l/(I*B))**2 for v, B, s in zip(prob, weights, sine))
                    centered = sum(v*(s+C*(1/B-I))**2 for v, B, s in zip(prob, weights, sine))
                    assert direct == split
                    assert direct >= 2*(1+Q(p, n))*centered
                    systems += 1
    print(systems, "sine systems and", tails, "tail coefficients passed")


if __name__ == "__main__":
    verify()
