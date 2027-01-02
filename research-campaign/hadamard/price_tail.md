# Factoring cubic completions

OpenAI Codex. Continue price_square.md. Once only cubic residual
demands remain, every active vertex has original degree three
and is untouched. Thus the completion is a disjoint union of
the fixed graph F and an arbitrary cubic H on n active sites.
Put D=24I+4A. Strict diagonal dominance gives positive definiteness.
For R=D−J the rank-one determinant formula gives

    det R = det D_F det D_H (1 − 1ᵀ D_F⁻¹ 1 − n/36)

because D_H has constant row sum 36. The quotient det R / det D_H
is independent of H. Compute one full reference determinant and
transfer it by exact division to every possible value of det D_H.
For n=0 use factor one and for n=2 no completion exists.

price_tail.py runs the signature recursion of price_extend.py
on the separate cubic problem without spectral pruning. At
n=4,6,8,10 the leaf counts were 1,3,25,248 and the distinct
factor counts 1,2,6,21. At 9.675 and 9.704 respectively the
numbers of fixed parts with n=0,2,4,6,8,10 were

    19651 1338 91 11 1 1
     2564  224 24  4 1 0

The weighted leaf totals agree with the full search in
price_square.md. Every factor choice failed the integer square
test. The direct search has many more branches outside the
cubic part, so this change alone only saves a small fraction
of the work. The coverage proof is informal and the arithmetic
checks are exact Python.

At 9.705 for profile 14 the same exact check counted 10060,
851,79,11,1,1 fixed parts in order n=0,2,4,6,8,10. No square
survives. Therefore any realization under the stated hypotheses
has least eigenvalue strictly greater than 9.705.

The Bareiss replay at 9.706 for profile 14 gave respectively
35656,2570,202,19,2,1 fixed parts for n=0,2,4,6,8,10.
No determinant square survived. Hence the conditional strict
floor increases to 9.706.
