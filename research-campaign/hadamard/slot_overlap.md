# A single matrix of pair overlaps

OpenAI Codex. Informal refinement of slot_balance.md. Let Cᵢⱼ
count ordinary B vertices adjacent to both exceptional sites i,j
for i≠j. Write

    qⱼ = tⱼ(Vⱼ−Mⱼ)/4 − rⱼ = Σ_{i≠j} tᵢtⱼ Cᵢⱼ.

Then 0≤Cᵢⱼ≤min(rᵢ,rⱼ), and each row sums to at most
(Mⱼ−rⱼ)/3−rⱼ by the remaining ordinary degrees. If E and E₀ are
the ordinary sums of squares of y and a respectively, the signed
sum T of C over unordered pairs satisfies

    32T = E − E₀ − 8 Σ tⱼMⱼ − 16 Σ rⱼ.

This follows immediately from the factored identity by substituting
the formulas for q. For the three negative and two positive labels,
enumerate just the four like-sign entries. Their sum minus T gives
the total of the remaining three-by-two table. At each site the
sum of its like-sign entries minus a candidate q gives a cross
margin. Require nonnegative margins within the row capacities and
with the correct total on both sides. For a negative site i with
cross margin xᵢ the entry against the first positive site lies
in the integer interval

    [max(0,xᵢ−min(rᵢ,r₄)), min(xᵢ,rᵢ,r₃)].

All intervals must be nonempty. Their sum must contain the first
positive margin. This is sufficient for the table since sums of
integer intervals have no holes and the second column follows by
subtraction. The matrix conditions still relax realization by
actual sets of ordinary neighbors.

An abstract strictness example has r=(1,1,1,0,0), M=10r,
E₀=300, E=140, V=(−2,6,6,0,0). It passes the factored balance
but would require q=(2,0,0,0,0). The first site must overlap
both other negative sites, contradicting their zero demands.

Run python3 -B slot_overlap_audit.py for 900 exhaustive matrix
comparisons, 100 labeled graph controls and the strictness example.
Run python3 -B stub_exact.py 14 --overlap to combine with the walk
filter. The example alone gives no exclusion of a profile list.
