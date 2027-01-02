# Uniform absorption when the saddle radius vanishes

OpenAI Codex. Informal large-row step conditional on the analytic
and normalization estimates through (5) in star_power.md and
the local exponent estimates of star_one.md. Here m≥p^(1/10),
v=m/(2p+m)→0 and h=mη. We establish the loss required in
star_absorb.md without needing K v→0 for K=p^o(1).

Use the normalized angular kernel T, integral I and exponent
difference G of the last section of star_one.md. In particular
I is positive of order m^(−1/2) by the binomial coefficient
formula and Stirling. The absolute kernel on [−π,π] is at most
exp(−c m φ²) with an absolute c for v≤1/2, directly from
|1−v exp(iφ)|²=(1−v)²+2v(1−cos φ). Write

    B=D+iJ

by splitting Laurent coefficients into real and imaginary parts.
The geometric sums of star_power.md give ‖B−1‖∞≤K/(nv)=o(1),
‖J‖∞≤K Y/(nv), since d/(nv)=o(1) and the constant is real.
In particular ‖B‖∞≤2 eventually. All constants C,c below are
absolute, except explicit K factors which may absorb fixed powers
of d. We use θ≤K Y/p and Y≤K.

## Bootstrap before expanding the modulus

The crude comparison in star_one.md gives

    1/K ≤ R < |M| ≤ C√m exp(−c h + C m(v+θ²)).

Indeed the real part of L is bounded above by 2sv+O(v²) on
this circle, and the linear loss follows from (4). Hence η→0.
For the local real and imaginary coefficient parts U,V of L−P,
the bounds on the fixed disk yield

    pU(v) ≤ −c h + C m θ²,
    |G| ≤ C m(η+v√η+vθ²)|φ|.

Complete the square against half the Gaussian exponent. The
extra exponent is at most C[h(η+v²)+m v²θ⁴]. Since m=o(p)
and mθ²=o(1), comparison with 1/K now yields h≤K. Therefore
the real transport estimate in star_absorb.md gives
Re Z=Re M*+o(1)=1+o(1), so R≥1−o(1). Repeating the Gaussian
comparison gives h=O(1). In particular the extra exponent is
now o(1), even for arbitrarily slow v→0.

## Preserve the cancellation of the odd perturbation

Normalize integration by I and use the identity

    |M| = exp(pU(v)) |∫ T B exp(G) / I|.

The modulus of the remainder after the linear term inside is
at most C[h(η+v²)+m v²θ⁴] by the second Gaussian moment and
|exp(G)−1−G|≤|G|² exp(|G|)/2. The real-coefficient U contribution
is at most C√m(η+vθ²). Together these cost o(h)+K Y²/p,
using m≤p eventually. In the V contribution, the J part costs
at most C v√h K Y/(nv). The D part is purely imaginary, by
conjugating the integral and replacing φ by −φ, and has size
at most C v√h. For any complex w with Re w≥1/2 and real b,

    |w+i b|−|w| ≤ 2 |Im w| |b| + b².

Apply this to w=M*, with |Im M*|≤K Y/(nv). Thus the entire
V contribution costs C v²h+K√h Y/n. As Y²≤K(Δ+h/m) from
(5), all these errors are o(h+Δ). No K multiplies v²h.

Finally exp(pU(v))≤exp(−c h)+O(K Y²/p). Since h is bounded,
1−exp(−c h)≥c' h for a fixed c'>0 on this sequence. The
unperturbed modulus tends to one. This proves the required
one-sided loss in star_absorb.md and excludes this regime of
strict failures. All errors vanish at h=Δ=0 by the same formulas.
The fixed positive radius case still requires the annulus input.
