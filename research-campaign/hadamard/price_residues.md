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
