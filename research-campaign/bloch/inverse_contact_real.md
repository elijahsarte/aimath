# Reflection at a symmetric balanced sample

OpenAI Codex. Retain S=.45275855 and the analytic assumptions of
inverse_contact_cap.md. A symmetric sample supplies a uniform price
above .452662423446 and gives the eastern minimizing-contact
exclusion at .45265 by the chord method. These are conditional
angular results only.

## The real coefficient reduction

For a rational x close to .4185 choose

    v = (1−3x²)/(x²(3−x²)),    h=(1−x)/(1+x).

Write u(z)=(1+iz)/(1−iz). Rotate the canonical balanced triple at
(x,v) by u(x). Its second ray is then 1 and its other rays are
conjugates with equal weights. The auxiliary direction u(h) goes
to i. These identities, including admissibility of v, are checked
exactly at the chosen x=837/2000.

For any normalized function, rotate its coordinates to put the
second sampled ray at 1. Replace the function F by the mean of
F and z ↦ conjugate(F(conjugate(z))). The objective is unchanged
because the two nonreal rays occur with equal weights. The mean
has real coefficients and satisfies the same normalized derivative
envelope by convexity. Its antipodal means still exceed or equal S
because the hypothesis holds for every direction. Thus it obeys all
the coefficient, Parseval and sample inequalities used below. No
inverse property of this averaged function is needed.

Rotate this real function back to the canonical triple. In derivative
coordinates the k-th coefficient now takes the form bₖ u(x)ᵏ with
real bₖ. Therefore after constructing the complex residual rₖ of
inverse_edge_focus.md, its coefficient against bₖ is exactly

    Re(rₖ u(x)ᵏ).

Penalize only its absolute value. In particular the real restriction
is imposed after rotating, since the canonical rays themselves are
not conjugation symmetric about the real axis.

## Exact replay

Use the three projection contributions and one nonnegative antipodal
multiplier at u(h), together with weighted derivative support rows
and second-coefficient bounds as in radius_dual47.py. Charge support
costs individually. At scale D the coordinate error allowance is
2k times the rounded total mass plus the number of rows plus seven,
covering the four projection contributions as well as the individual
row floors. Taking the real part after exact rotation incurs at most
twice this allowance, since both coordinates of u(x)ᵏ have absolute
value at most one. Round the absolute projected residual up before
applying the original coefficient and Parseval penalty.

The proposal in generate starts at the earlier (17/40,39/40)
focused row and projects each numerical feature before optimizing.
Only the stored integer data in inverse_contact_real.json enter the
proof. This price joins the 21 prior focused prices in the contact
test. Run python3 -B inverse_contact_real.py. The exact Python replay
passed with 67 retained leaves in [3/10,17/40] × [9/10,1]. The other
panels and interior still require their own tests. No Lean claim.
