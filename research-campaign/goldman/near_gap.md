# Goodman with a small nonzero first logarithmic coefficient

**Informal theorem with exact scalar certificates.** Let f be at most
p-valent and analytic on the open unit disk, p≥2, with initial term
bₚ zᵖ. If |bₚ₊₁| ≤ p|bₚ|/100, every Goodman row above p holds strictly.
This allows a nonzero coefficient at p+1. It does not handle a zero of
lower multiplicity or arbitrary bₚ₊₁.

Normalize bₚ=1 and write f=zᵖA=gᵖ with g=z exp L, L(0)=0. The logarithm
exists by gap.md. Thus |l₁|=|bₚ₊₁|/p≤δ=1/100. The target for offset j
is D=binom(2p+j−1,j). Offset one is immediate.

## Finite offsets

For 0<λ≤2 set H=A^(−λ/(2p)). The winding integral in gap.md still gives
Σ_{i≥2}(2i−λ)|hᵢ|²≤λ, because the omitted i=1 term is nonnegative.
At λ=2 apply the same circle identity before letting the radius tend
to one. Cauchy–Schwarz now gives

    |H−1| ≤ λδr/2 + (Σ_{i≥2} λ r^{2i}/(2i−λ))^{1/2} = B.

Hence |bₚ₊ⱼ| ≤ r^{−j}(1−B)^{−2p/λ} for B<1. For 2≤j≤p
take λ=2 and r=j/(4p). Then B≤δr+r²/√(1−r²)≤31r/100.
By concavity of log, (1−B)ᵖ≥(1−31/400)ʲ≥(9/10)ʲ. Since
D≥(4p/j)ʲ/2 by the factorial bound in cones.md, the ratio is at most
2(5/9)ʲ<1. The choice of a radius linear in j/p accommodates the
new linear term uniformly at large p.

For p=2 the first three intervals of cones.py now reach j=44.
For p≥3 the first three cones and the replacement last cone
[60p,100p] with (r,λ)=(979/1000,2/5) cover p≤j≤100p. The
log-concavity and addition argument in cones.md is unchanged since B
does not depend on p. The script near_gap.py checks all 30 endpoints.

## The analytic tail

In the averaged logarithmic energy argument of tail.md and double_tail.md,
keep the n=1 term separate. At multiplier β>0 it contributes at most
(r+βm₁)δ≤(1+β)δ after discarding the negative quadratic term.
The choice β=√(X/Z) in double_tail.md is ≤1 since the ratio of the
nth summands of X and Z is (nt/(exp(nt)−1))²≤1. This choice may be
fixed before the dominated limit. Thus both radial bounds for U
increase by at most 2δ.

For p=2 the 308 radial comparisons still give C=3/10 up to r=.999.
The finer integral certificate integral(1000)<1.425 then gives
U(r)≤−2 log(1−r)−2r+1.445, so C=1/3 works above .999.
The integrated comparison in double_tail.md now starts at N=47
(j=45) with W(47)>3/10+(6/5)(3/49)³, where 3/49 safely exceeds
3/50. At N=2997 use W(2997)>1/3+(6/5)10^{−9}. Monotonicity
covers all larger N in the respective ranges.

For p≥3 start the integration of tail.md at r₀=17/18. The same
uniform bound for U gives M(r)≤(643/1000)r/(1−r)² for r≥r₀.
Consequently (2) in tail.md holds with 20 replaced in both places
by 18, and A=643/1000. For j≥100p, the last comparisons in that
note with these replacements are checked in near_gap.py. Using
the older starting point 19/20 and the rounded A=635/1000 misses
the p=3 scalar test. Moving the start slightly earlier reduces the
initial-circle contribution enough to recover strictness.

Run python3 -B research-campaign/goldman/near_gap.py with assertions
enabled. Rational and directed fixed-point checks only. The analytic
proof has not been formalized in Lean.
