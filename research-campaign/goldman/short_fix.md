# Correction to the short offsets for nonzero first coefficient

The finite-offset paragraph of near_gap.md divides by a spurious
factor 2ʲ when using r=j/(4p). The same paragraph was invoked in
two_thirds.md, tenth.md and dyadic.md. Replace that argument in all
four notes by the following proof. All theorem statements stand.

Assume p≥2, |l₁|≤δ≤1/10 in the normalized saturated case. The
offset j=1 is immediate. For 2≤j≤p take λ=2 and **r=j/(2p)**.
The area inequality of near_gap.md gives

    B≤r(δ+r/√(1−r²))≤.68r

since r≤1/2 and 1/√3<.58. Hence (1−B)ᵖ≥.66ʲ by concavity
of log with weight j/p. Also j!≤2(j/2)ʲ by induction from
j=1 using (1+1/j)ʲ≥2. Therefore D≥(4p/j)ʲ/2 and

    |bₚ₊ⱼ|/D ≤ r^{−j} (1−B)^{−p}/D ≤ 2/(2·.66)ʲ.

This is strictly below one for j≥3. For j=2 and p≥3, r≤1/3,
so 1/√8<.36 allows .46 instead of .68 and .77 instead of .66.
Now 2/(2·.77)²<1. Finally for p=j=2 use D=10 directly and
4/.66²<10. The constants are checked in short_fix.py. The
analytic proof remains informal.
