# A product obstruction for three contact gaps

OpenAI Codex. Keep q,m,S and the maximizing center from
inverse_contact.md. For three balancing contacts with cyclic
gaps below π, write x,y,z for π minus the respective gaps.
They are positive and sum to π. Let K bound |q⁽⁴⁾|. Then

    48(S−m) ≤ K min(xy,yz,zx)².

To prove the inequality for xy put the remaining gap between
contacts at angles 0 and x+y. The third contact can then be
taken at π+x by exchanging x,y if needed. At its antipode
the condition on the antipodal mean gives q(x)−m≥2(S−m).

Subtract the constant m from q. The resulting function has
double zeros at 0 and x+y. Subtract also a multiple of
t²(t−x−y)² making the value at x zero. Four applications of
Rolle's theorem give a vanishing fourth derivative somewhere
between the endpoints, so the multiple is bounded above by
K/24. This proves the inequality. Relabeling gives both other
products. The constant is inherited from inverse_hermite.md,
adding .253 for the center term.

In the canonical coordinates around the shortest gap we have
x+y=4 arctan t and |x−y|=4 arctan(tv) after relabeling. Thus

    xy = 4(arctan² t − arctan²(tv)) ≤ 4t²(1−v²).

For the last inequality integrate 2 arctan(s)/(1+s²) ≤ 2s.
At S=.452085 the exact check in inverse_contact_gaps.py shows
that m<.452 requires all three products greater than .00558.
In particular t>.0373. Likewise m<.45201 requires each product
greater than .0052 and t>.036. This supplies an independent
short-gap constraint on possible failures. The established
uniform anchor test on t≤.075 remains valid and stronger there.
The reasoning about contacts is informal.
