# Matching the even logarithm on annuli

OpenAI Codex. Informal improvement of the positive-radius step
of star_fixed_radius.md. Assume the angular flux and annular
saddle lemmas of star_growth.md and star_annulus.md as extended
to v≥v₀>0 in star_one.md. Let q=1−v and use the normalization
and uniform energy result of star_uniform_energy.md. Then

    |M| ≤ exp(−c pη) (Re M* + C θ²(q²+1/p)).                     (1)

Here θ bounds fixed annular norms of the odd Laurent part at
the rate C H Y/p. Constants may depend on v₀. Thus the cost
previously estimated by pθ² is smaller by a factor at least p
and by order p² for q≤p^(−1/2). This includes arbitrary rows
as v tends to one.

## A zero-mean reference without constant adjustment

Write * on Laurent functions for coefficientwise conjugation.
On a fixed annulus containing a≤|z|≤2 for a sufficiently small
fixed a<v₀/4, take the logarithm of B near one. Its constant
coefficient is zero by the product representation. Put

    D=(B+B*)/2,   J=(B−B*)/(2i),   C₀=exp((log B+log B*)/2).

Then C₀ has real symmetric Laurent coefficients, its logarithm
has zero constant, and C₀²=D²+J². The antisymmetric J vanishes
at z=1. On v₀≤|z|≤1 we have |J(z)|≤C θ |1−z| by factoring
z^j−z^(−j) termwise and summing the differentiated geometric
bounds of star_uniform_energy.md. Thus

    |C₀(z)−D(z)| ≤ C θ² |1−z|²,                                 (2)

since the denominator C₀+D tends to two uniformly. In contrast
the exponential of the mean of log D is generally not one.
No rescaling of D is needed.

## Bottom arc and propagation

Set P=−2 log(1−z), L=−2 log g+(log B)/p, P*=P+(log C₀)/p.
The even logarithmic corrections agree exactly. Thus on the
inner circle of radius a the difference of centered half-arc
integrals of Re P* and Re L is bounded below by

    (2ae − C a²(η+θ²/p²)) sin x

for half length x, using the higher real-mode estimate in
star_uniform_energy.md and |sin(jx)|≤j sin x. By the slope
bound the coefficient is ≥c a η−C a θ²/p² after fixing a
small enough. We may first use θ from the unit disk extension
in the energy estimate and enlarge θ to include annulus bounds
after a is fixed. No a-dependent constant multiplies the leading
energy term before a is chosen.

For s≥1/2 the even part of Re L is increasing in cosine with
derivative ≥a/2 by its first mode, the absolute higher-mode bounds
and the o(1) correction. The odd part is bounded in absolute
value by b |sin t| at angle t with b=C a²√E+Cₐ θ/p. Thus the
gain from selecting any other set of measure 2x instead of the
centered arc costs ≤C(b²/a) sin x. Indeed on either half-circle
the gain density after subtracting the boundary height is at
most (b sin t−(a/2)|cos t−cos x|)₊ for t∈[0,π]. It vanishes
unless |t−x|≤2π b/a by the half-angle bound in star_clusters.md.
The integrand is at most b(sin x+2π b/a) there and the measure
of the relevant symmetric difference is bounded by C times
min(sin x,b/a). This proves the gain estimate. Its C a³ E
term can be absorbed. For s<1/2 compare the two leading modes
directly. The uniform higher-mode and Laurent errors contribute
at most (C a²+o(1)) sin x by mean zero and the shorter of the
two complementary lengths, and η is bounded. In both cases

    P₀=P*+Kₐ θ² z/p²

gives a gap ≥cₐ η sin x on the inner circle for sufficiently
large fixed Kₐ.

On the outer boundary the symmetric log C₀ has zero real
radial derivative, while the new linear term has nonnegative
centered arc derivative. The reference angular profile stays
decreasing by the uniform derivative bounds in cosine and the
positive derivative 2r/(1−2r cos t+r²)≥a/2 of Re P. The star
comparison of star_clusters.md with its harmonic minorant
cₐ η sin x cosh(log r)/cosh(log a) gives height loss ≥c′ₐ η
at each saddle radius. Moreover p(P₀−P)=o(1) uniformly on
v₀/2≤|z|≤2, as required by star_annulus.md.

## Absolute coefficient error

Apply the annular saddle lemma. The remaining reference multiplier
is C₀ exp(Kₐ θ² z/p), whose difference from D on |z|=v costs
Cₐ θ²(|1−z|²+1/p) by (2). Multiplying D by the pure model
(1−z)^(−2p) gives precisely Re M* after normalization. For
an absolute bound on the difference write z=v exp(iqt).
Then |1−z|²≤q²(1+t²). The absolute weight normalized by its
peak is

    |q/(1−z)|^(2p) ≤ (1+4v₀ t²/π²)^(−p),   |t|≤π/q.

Its integral against 1+t² is O(p^(−1/2)) by the same moment
bound as in star_all.md. The signed pure integral is comparable
to p^(−1/2) by Stirling. This proves (1), conditional on the
stated angular and saddle inputs. This estimate alone does not
settle the unrestricted coefficient problem.

Run python3 -B star_even_log.py for exact Laurent identities
and the normalized second-moment bound. No Lean promotion.
