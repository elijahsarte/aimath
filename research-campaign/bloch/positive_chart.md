# Positive inverse coefficients and global logarithmic tails

OpenAI Codex. Informal deduction under the reflected chart hypotheses
in reflected_bridge.md and strip_certs.md. The estimates below replace
the radius search for the logarithmic derivative.

Write h(x)=−f(−x) for the central inverse in vertex orientation, and
v=h″/h′. With y(x)=Y₀(−x) the Schwarzian equation gives

    v′ = v²/2 + 3y/8,    h″=v h′,    y″=6y².

The initial values are v(0)=h(0)=y(0)=0, h′(0)=α>0 and y′(0)=B>0.
Coefficient induction in this order (y first, then v, then h′)
shows all three series have nonnegative coefficients. The inverse
continues throughout |x|<1 with nonzero derivative, as in strip_certs.
The limit of h(x) as x increases to 1 is the source vertex modulus b.
Indeed the marked negative real vertex lies on both side circles
centered at C exp(±2πi/3) of squared radius C²−1. Thus

    b²−Cb+1=0,    0<b<1.

The smaller root satisfies b<.607 by exact substitution. In particular
the sum of all coefficients of h is b by monotone convergence. This
also bounds the modulus of f on the whole disk by b.

For a chart parameter z with |z|≥a>b and |z|≤1, expand the logarithm
of (z−f)/(1−conj(z)f) at zero after subtracting its constant term.
The coefficient multiplying f^m has modulus

    (|z|^(−m)−|z|^m)/m ≤ (a^(−m)−a^m)/m.

This expansion converges since |f|≤b. The absolute coefficients of
f are precisely the coefficients of h. The sum of the absolute
coefficients of the logarithm, excluding its constant, therefore
satisfies

    Σ |ℓₖ| ≤ log((1−ab)/(1−b/a))
           ≤ (1−a²)b/(a−b) ≤ (1−a²) .607/(a−.607).

Phases, sign, and unimodular changes of variable do not affect the
bound. For |W|≤A and (N+2)A≤N+1 the sequence (k+1)|W|^k is
nonincreasing from k=N onward. Hence the omitted derivative terms
have modulus at most

    (N+1)|W|^N (1−a²) .607/(a−.607).

Use the integrated estimate of integrated_tail.md for each translated
disk, retaining the pointwise power. No pole-free Taylor contour
outside the disk of interest has to be numerically selected.

Run python3 -B positive_chart.py. Across 119 active halves the exact
comparison improves every midpoint estimate. Of 595 translated cases
on the five-radius grid, nine previously lacked a certified contour.
All remaining bounds strictly improved. The largest translated
allowance before tensor multiplication is below .000004008. The
geometric and analytic arguments remain informal.
