# Exact integer targets from projected sign columns

OpenAI Codex. Informal refinement of slot_ternary.md. Let G be
the ordinary adjacency matrix on one axis. Let S consist of the
ordinary sign rows including their five exceptional positions.
With U the seven site attributes of slot_arc_parity.md, put
V=GU. Each row of V is known once the corresponding tail option
is fixed. In a completion

    4 UᵀV = (SᵀU)ᵀ(SᵀU) − 24 UᵀU + (Uᵀ1)(1ᵀU).

This follows from SSᵀ=24I−J+4G. For a column u of U, the first
five entries of Sᵀu follow from the heads. For the rest evaluate
the signed products of u with each option at the corresponding
site in the opposite orientation. Keep this column if each
opposite site has only one possible product. Thus every pair of
kept columns i,j gives a specific integer target for (UᵀV)ᵢⱼ.
Reject an indivisible numerator or an odd diagonal target,
since every diagonal term counts an undirected product twice.

For each target reduce options by exact scalar sum support. A
site k choosing an option with V entry v at j contributes Uₖᵢv.
Compute all attainable integer sums through each prefix. Starting
at the final target, go backwards retaining every summand that
can reach a retained sum from the preceding prefix. This handles
negative values and gaps. For instance, with two domains {0,12}
and {0,24} the sum six passes residues modulo two and three yet
has no exact support. This is a scalar example only. Repeat the
test on both axes as part of the existing propagation. Each test
preserves the chosen entries of every actual rectangle.

Run python3 -B slot_integer_audit.py for 500 independent scalar
enumerations and 300 sign families with directly computed graphs.
The latter consist of rows with 13 positives in 23 positions, all
pairwise positive intersections seven or eight. The audit checks
6,779 full and 475 partial projected entries, including arbitrary
signed attributes. No actual profile count or Lean certification.
Use python3 -B stub_exact.py 14 --integer --signed for integration.
