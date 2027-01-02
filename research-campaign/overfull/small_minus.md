# The contracted exterior at one fewer color for every order

OpenAI Codex. Informal theorem with exact finite cases. Let X be
a loopless multigraph on an apex and n≥1 tips. Assume simplicity
among the tips. For any integer k≥n−1, a proper k-edge-coloring
exists precisely when degrees are at most k and each odd set S
spans at most k(|S|−1)/2 edges. Use even_small.md for k≥n
and small_fans.md with its prerequisites for k=n−1 and n≥9.
Here is the finite verification of the remaining cases.

## Coverage by enlargements

Sort the port counts in decreasing order, enumerating every
integer partition of each sum from 0 through k padded to n.
Start with all tip pairs present. For a fixed vector p write
a row (M,b) to require at least b missing pairs in M.

* At tip i use the star of i and b=n−1+pᵢ−k.
* For each s-element tip subset U with s≥2 use its internal
  pairs and b=binom(s,2)−k floor(s/2), adding p(U) to b if
  s is even. This tests U alone for odd s, and U plus the
  apex for even s.

These are exactly the necessary tests since the apex degree
is already bounded and singletons have no loops. Drop
nonpositive bounds. Pick a violated row with fewest surviving
pairs and branch over which one to omit. A feasible graph
contained in the current graph must omit at least one of
these pairs. Stop on satisfaction of all rows. Repeated
states may be skipped since every step adds an omission.

Within one branching step retain one pair per unordered pair
of signatures. A signature is the port count together with
the **labeled** set of current missing neighbors. Two equal
signatures can be interchanged preserving all ports and
current edges. Permutations within each class take any
candidate pair to its representative. They take a feasible
target to another feasible target contained in that branch.
The chosen violated row itself need not be fixed. This proves
coverage up to relabeling and deleting edges.

## Verification

Run python3 -B small_minus.py with g++ available. The driver
compiles small_minus.cpp in temporary storage, reusing the
existing dense_apex.cpp witness search with palette n−1.
Each terminal graph receives consecutive disjoint port
colors. This loses no generality by permuting colors. The
bounded search can only propose an assignment or fail the
audit. Python checks every bit mask, the full edge list,
color range and availability at both endpoints.

| Tips | Port vectors | Terminal graphs | Edges checked including ports |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 2 | 2 | 2 |
| 3 | 4 | 4 | 12 |
| 4 | 7 | 27 | 162 |
| 5 | 12 | 105 | 1045 |
| 6 | 19 | 1658 | 24852 |
| 7 | 30 | 3438 | 72544 |
| 8 | 45 | 200346 | 5609582 |

The pure Python depth-first witness finder took too long on
eight tips. The bounded deterministic restarts above passed
the entire enumeration. Counts include isomorphic cases.
The graph argument and finite enumeration have no Lean promotion.

## Separate formal result

OddDeficits.lean proves a general lemma used by odd_minus.md.
For a finite set and nonnegative integer deficits totaling 2L,
each at most L, there is a list of L loopless pairs with
exactly those degrees, allowing repeated pairs. If every
deficit is strictly below L, any two distinct positive sites
can be prescribed as the first pair. The proof removes the
two largest deficits for the unrestricted induction. In the
prescribed step, the strict bound already suffices for all
untouched sites. The file passed direct Lean 4.37.0-rc1
with warnings as errors. The axiom reports for step, pair
and forced contain only propext, Classical.choice and Quot.sound.

For the original simple graph a tight odd set with at most
k+1 exterior vertices therefore leaves a colorable exterior
after contraction. Gluing still requires a coloring inside
the tight set. Larger exteriors and graphs with no such
tight set remain outside this result.
