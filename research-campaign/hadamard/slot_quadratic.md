# Quadratic neighbor moments coupled across orientations

OpenAI Codex. Informal refinement of slot_integer.md. Write the
ordinary rectangle as W, its ordinary row heads as Y, and the
ordinary column heads as X (one row per ordinary column). Write
G,H for the two ordinary adjacency matrices. Thus

    WWᵀ = 24I − J + 4G − YYᵀ
    WᵀW = 24I − J + 4H − XXᵀ.

Take U on the row side and B on the column side to be the fixed
attribute matrices including the leading ones. Put V=GU and
D=HB. The chosen row at site k determines Vₖ and the chosen
column at site l determines Dₗ. As in slot_integer.md retain the
columns i for which pᵢ=Wᵀuᵢ is constant among remaining options.
Then

    Wpᵢ = (24I − J − YYᵀ)uᵢ + 4vᵢ = rᵢ.

Suppose a positive integer s and signed integer vector c satisfy
Bc=s pᵢ. Find one such representation by rational elimination if
it exists. For every retained j use the identity

    s rᵢᵀrⱼ − 4 pⱼᵀD c = s pⱼᵀ(24I − J − XXᵀ)pᵢ.

Indeed rᵢᵀrⱼ contracts WᵀW with pᵢ and pⱼ, and s H pᵢ=D c.
The left side is a sum of independent option costs, with row k
contributing s rₖᵢ rₖⱼ and column l contributing −4 pₗⱼ (D c)ₗ.
Each row cost uses a single option to determine both factors.
Impose the exact sum using the integer support algorithm. Reverse
orientations and repeat to closure. This is valid even if U or B
has dependent columns. In particular these are quadratic tests
on V that do not require separately guessing VᵀV.

Run python3 -B slot_quadratic_audit.py. One hundred random central
sign arrays have head parities chosen to make both Gram expressions
integral. Their induced G,H can be signed, which is sufficient for
this algebraic test. At least three projected columns per trial
have twice their value inside B. Directly forming G,H verifies
900 identities and a unit perturbation of one column margin was
detected in every trial. Two small elimination examples check
denominators and inconsistent systems. The integrated command is
python3 -B stub_exact.py 14 --quadratic --signed. No real profile
count or Lean result is claimed.
