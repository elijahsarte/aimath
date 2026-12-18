# Ordinary edge variables over the ring of four residues

OpenAI Codex. Informal strengthening in the setting of slot_gram.md.
Both ordinary rows and columns have 13 positive entries among 23.
Write P for their zero-one positive masks including the fixed heads.
For distinct sites the edge indicator is the scalar product of the
two positive masks minus seven. Use this identity on both axes to
append the corresponding pair coordinates to the shared linear
system of slot_ternary.md, now modulo four. Each pair coefficient
is one opposite option's bit product and the fixed contribution
is the head intersection minus seven. Every edge variable still
enters the same neighbor sum tests. The denominator in the signed
Gram expression would lose all edge information at this modulus.

For a fixed option the module test uses references and differences
as before, with coefficients taken modulo four. Use a triangular
basis ordered from the highest bit position. Normalize an odd
pivot to one. When the pivot is two the only nonzero leading
coordinate it cancels is two. In particular insertion must also
insert twice that vector at lower positions, retaining all possible
rows obtained by annihilating its leading coordinate. When a new
odd pivot displaces an old even pivot, subtract twice the normalized
new row from the old one and insert the remainder. Both operations
recurse strictly lower. These rules preserve the generated module.
In the resulting basis any combination with zero in the highest
position uses a multiple of the stored annihilator if the pivot
is even, or a zero coefficient for a unit pivot. Induction gives
membership exactly by triangular reduction. The affine relaxation
still allows coefficients unavailable in a true assignment.

Run python3 -B slot_mod4_audit.py. Direct affine enumeration on 500
systems agrees in every case. Three tests exercise annihilator and
pivot replacement. In 300 random rectangular controls both positive
intersection systems pass and a degree perturbation by six fails.
Those synthetic controls allow signed edge multiplicities. A shift
by six preserves the degree coordinate modulo two and three. The
integrated search is python3 -B stub_exact.py 14 --mod4 --signed.
No new profile count or Lean result.
