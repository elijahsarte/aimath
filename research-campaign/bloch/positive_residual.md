# Subtract the known prefix from the positive mass

OpenAI Codex. Continue the informal argument of positive_chart.md.
For s=|z| and h(x)=−f(−x), a coefficientwise majorant for the
absolute logarithmic series, divided by 1−s², is

    g_s(x) = ∫₀^{h(x)} du / ((s−u)(1−su)).

As a series in u the integrand has coefficient at k equal to

    (1/s) Σ_{j=0}^k s^(2j−k).

This is decreasing in s on (0,1), since each pair of opposite
powers has nonpositive derivative there. Integration preserves
the order and substitution of h does as well by positivity.
Consequently for a≤s the true omitted absolute logarithmic mass
after degree N is bounded by

    (1−s²) ( g_a(1) − Σ_{k=1}^N [x^k]g_a ).

Use a rounded down to hundredths. At the vertex, substitution in
the quadratic yields b<.605000334. Thus g_a(1) is bounded by
−log(1−u)/(1−a²), with u=(1−a²) .605000334/(a(1−a .605000334)).
Take 48 terms followed by the elementary geometric remainder
u^49/(49(1−u)). For the lower prefix compute

    g′_a(x)=α/((P(−x)+aD(−x))(D(−x)+aP(−x)))

by the Wronskian. Divide each coefficient by one more than its
index. This needs only the previously enclosed series through
degree 101. The same power-weight argument as in positive_chart.md
now bounds the derivative tail from degree 102, or any positive
spatial average using that bound.

Run python3 -B positive_residual.py. Exact rational and ball
calculations give a residual less than .115 times the original
majorant for each of the 119 active halves. This includes the
rounding loss of using a coarser grid for a.
