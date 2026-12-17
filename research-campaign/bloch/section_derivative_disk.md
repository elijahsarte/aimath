# Retaining the derivative disk center on shifted arcs

OpenAI Codex. Work under the assumptions of section_double_zero.md.
Keep the dependence between the value and derivative in the Schwarz–Pick
bound instead of applying the triangle inequality before maximizing.

Write z=id+Su, |u|=1, w=z/b, v=|w|², a=1−b², X=F(w)=a f′(z) and
K=S²/[ab(1−a²)]. The double-zero normalization gives G=w²h and

    (1−a²)F′ = 2(X−a)(1−aX)/w + w²(1−aX)² h′.

Using |h′|≤(1−|h|²)/(1−v), the last term has modulus at most

    [v²|1−aX|² − |X−a|²]/[(1−v)v].

For the shifted projection y, bound y″+y=Re(Sf′−S²u f″). Put
T+iJ=2u/w. With X=x+ij, one obtains

    (y″+y)/K ≤ C+Lx+Mj−(A−P)x²−2aJxj−(A+P)j²,

where

    A=(1−a²v²)/[(1−v)v], P=aT, C=P+(v²−a²)/[(1−v)v],
    L=S/(aK)−(1+a²)T+2a(1+v)/v, M=(1+a²)J.

The quadratic matrix has trace 2A and determinant D=A²−4a²/v.
When both are positive it is positive definite, so completion of the
square gives the upper bound

    K [C+((A+P)L²+J²(1+a²)((A−P)(1+a²)−2aL))/(4D)].

Only the imaginary part λ of u varies in the rational interval check.
Indeed H=|z|²=S²+d²+2Sdλ, v=H/b², T=b(1+(S²−d²)/H)/S, and
J²=4b²d²(1−λ²)/H². Each original arc stays within a quadrant, hence
λ is monotone. The script encloses the entire arc with the interval
between its endpoint λ values.

For each of the 508 reflected arcs choose b equal to
round(82+6 max λ)/100, taking the maximum at the arc endpoints.
This rational choice need not be optimal. Take the smaller of this cap
and section_double_zero.bounds on each arc. The previous unequal endpoint
test then passes at target .448602291402, threshold .448602318309 and
vertical offset .05365573562691. The new threshold is .000000025907
higher than the previous one. The witness search used floating-point
proposals, but section_derivative_disk.py uses only the fixed rational
witness and exact arithmetic. The grid exclusion for a different
interpolation gate does not constrain this one.
