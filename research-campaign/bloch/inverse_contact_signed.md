# Charging both outer displacements to the same curvature estimate

OpenAI Codex. Informal comparison under the analytic assumptions
of inverse_contact_perp.md. Retain its notation, and let L be
the test level. Work under m<L with m≥F=.4527465. Thus
q″≤K=B−F. Use g for the actual angular gap and g₀≤g≤G for
its interval bounds. The sample gap is g′. All derivative
bounds below come from the preceding certificates.

## Contact curvature and the signed kernel

At either outer contact let d₀=K−q″ there. Moving by g to
the corresponding perpendicular direction gives an increase
of at most (K−d₀)g²/2+Vg³/6. At the other contact use
Kg²/2. Averaging and using E≥S yields, for G>0,

    0 ≤ d₀ ≤ 2K−4(S−L)/G²+VG/3.

Indeed g=0 is impossible since m<S. Use zero as a floor
for the bound on boxes where the assumptions already contradict
each other.

In inverse_contact_cancel.md write γ for the slope-to-value
price ratio and d for the length of the arc having the signed
kernel. Its excess over constant curvature is

    I=∫₀ᵈ (u−d+γ) f(u) du,    f=K−q″.

For d≤2γ integrate by parts using the tail integral
H(u)=γ(d−u)−(d−u)²/2≥0. Then

    I ≤ d₀ H(0)+V∫₀ᵈ H(u)du ≤ d₀ γ²/2 + 2Vγ³/3.

The integral increases through d=2γ. For d≥2γ discard the
nonpositive part before d−2γ and apply the same formula on
the last 2γ, where the new H(0)=0. Thus the allowance K+.79
can be reduced to the lesser of itself and d₀+4Vγ/3 with
the upper bound for d₀. This improves the integrated test.

For the middle displacement retain signed initial and sample
angles. Its variable quadratic price uses
α²/2+αβ₁/3+β₁²/6 where β₁=lα+(1−l)β. This is convex in
(α,β), so take the maximum over the four corners obtained by
the alternating third and fifth degree arctangent bounds.
The shape of the price follows by integrating the squared
linear interpolation as in inverse_contact_rotate.md.

## A deduction for unequal displacements

Use the notation A,C,D of inverse_contact_perp.md. The
second derivative of the outer average f at g is nonnegative,
since both contacts are minima. Hence D=−∫₀ᵍ f″(u)du≤Vg²/2.
In either of the two support prices there, use E≥S,
q(0)≤L+Kα²/2 and λ<1. Taylor expansion gives

    f″(g) ≤ P−S+μ(L+Kα²/2−.455)+(μ−ξ)VG²/2
             + V max(|g₀−ξ|,|G−ξ|)+WG²/2.

Let U be the lesser of K and these two bounds. If r bounds
|g′−g| and s bounds |β−α|, both outer displacements have
magnitude at most R₀=r+ls. Each also has magnitude at least
b=max(0,dist(g′,[g₀,G])−ls), using an interval enclosure
for g′ in this distance.

For each outer arc with displacement z, the increase from
m is at most Kz²/2. Taylor through second order also gives
(q″ at contact + VR₀/3) z²/2. If the outer weights are a,c,
we can deduct from the original weighted K bound at least

    min(a,c) b² max(0,K−U−VR₀/3).

Indeed take the positive part of each individual saving
before replacing its weight and squared length by their
common lower bounds. Then use the sum of the two contact
curvatures at most 2U. For the middle contribution the
constant curvature term still increases after replacing m
by L in the total bound, since its weight times 1−cos h
is below one.

## Evidence

Run python3 -B inverse_contact_signed.py for reconstruction.
This is a conditional estimate. The eastern component uses
the earlier input table. Ordinary subdivision to depth 48
alone left a box at .4527471. With the new bounds at depth
46 the cover uses 41 ordinary, three midpoint and 45 integrated
leaves. At .4527472 an unresolved box remains. The unchanged
western, interior, shifted and Hermite comparisons are needed
for the conditional global result. No Lean promotion.
