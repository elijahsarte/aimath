# Midpoint obstruction to two nearly opposite contacts

OpenAI Codex. Informal large-antipodal reduction. Take p(θ) to be
the radial projection on the centered circle in inverse_disk.md.
Suppose its antipodal means are at least S. Use p″≤M=1.769 and
the interval of radius .12604 in inverse_slope_cover.md. Choose
the maximizing center c there as in inverse_disk.md. Denote the
minimum of q(θ)=p(θ)−Re(c exp(−iθ)) by m. A contact means q=m.

For two contacts separated by π−2δ, 0≤δ≤π/2, the following holds.

    m ≥ S − Mδ²/2 − .253 δ³/3.

Indeed m≥min p by taking the zero center, and m≤max p−|c| by
testing the direction along c. Hence |c|≤2(.12604)<.253. Rotate
coordinates so the contacts have angles −δ and π+δ. Write
h(θ)=a cos θ+b sin θ for the center term. At both contacts p=m+h
and p′=h′ since q′=0. Apply the one-sided Taylor bound to p,
forward from −δ to zero and backward from π+δ to π. Averaging gives

    S ≤ (p(0)+p(π))/2 ≤ m + Mδ²/2 + b(δ cos δ−sin δ).

The absolute center correction is bounded by |c| times the integral
of x sin x from zero to δ, hence by .253 δ³/3. In particular the
center dependence costs only cubic order here.

## Removing the top of the canonical domain

If m<S the minimizing contacts contain a balanced triple without
an antipodal pair by inverse_disk.md. Use its shortest gap 2θ and
reflect to make φ nonnegative. Then 0≤φ≤θ≤π/3. One contact gap
equals π−θ+φ. Put t=tan(θ/2), tv=tan(φ/2). Thus

    δ = arctan(t) − arctan(tv) ≤ t(1−v)/(1+t²v).

This upper bound increases with t on [0,1) and decreases with v.
For v≥39/40 the shortest gap constraint
(3−t²)t²v≤1−3t² forces t<17/40 by monotonicity in t. With
S=.452085 from the opposite shifted-circle comparison, the entire
region v≥39/40 therefore implies m>.45201275. No dual prices
in this region are needed to exclude a failing maximizing center
at .452 or .45201. The bound applies at minimizing contacts,
so it cannot be inserted as a uniform price in neighboring
interpolations. Common boundary lower bounds used elsewhere
must still be obtained independently.

Run python3 -B inverse_contact.py for the rational checks, including
the projection and second derivative certificates. This argument
does not cover the rest of the domain or claim a higher joint bound.
