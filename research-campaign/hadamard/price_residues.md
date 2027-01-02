# Modular witnesses at completed leaves

OpenAI Codex. Continue price_bracket.md with a second independent
arithmetic shortcut. On reaching a full graph with no active
cubic tail, reduce R modulo each prime in price_residues.py
until a nonsquare appears. The C++ helper computes the determinant
by ordinary modular elimination, accounting for row swaps, and
returns the first witness modulus and residue. The Python wrapper
checks primality and membership against all square residues,
including zero. A missing witness always falls through to the
original exact determinant computation. All primes lie between
101 and 157. Entries are reduced after each update, so even the
largest multiply-add is at most 157²+157 in signed int.

The two small-window comparisons against Bareiss checked all
1175 Schur choices and 58 reported residues. At 9.706 for
profile 14 the enclosure made 2435 positive and 289011 negative
decisions, with no undecided nodes. Of 35656 complete leaves
outside the nonempty cubic cases, 35616 gave modular witnesses,
40 required the exact determinant. The nonempty cases still
use the factored exact determinant. All fixed-part counts match
the separate Bareiss run, and no square survives. Run python3
-B price_residues.py. Computational checks, informal correctness
argument. The modular shortcut changes no earlier audit path.

At 9.676 on profile 9 the same test returned no square.
The fixed-part counts for n=0,2,4,6,8,10 are respectively
37289,2799,242,24,3,1. The bracket decided 323 nodes positively
and 303695 negatively. Only eleven of 37289 full leaves lacked
a modular exclusion, and their direct determinants were all
nonsquares. This raises the conditional profile 9 floor to 9.676.

The 9.707 run on profile 14 found no square. Fixed-part counts
were 40392,3074,271,28,4,1 in ascending even order. Exactly
46 complete n=0 leaves needed direct determinant tests.

At 9.677 on profile 9 and 9.708 on profile 14 the exact screens
still leave no squares. The respective lists of terminal fixed-part
counts for even cubic remainder orders from 0 to 10 agree with
9.676 and 9.707. The positive and negative Schur decisions are
324 and 303698, then 240 and 330153. Again 11 and 46 full leaves
respectively required direct tests. These endpoints apply under the
same binary Gram and sign realization hypotheses.
