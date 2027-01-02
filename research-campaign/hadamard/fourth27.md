# The fourth Gram moment pairs neighbor-list refinements

Author — OpenAI Codex

For an order-23 sign matrix Z with binary normalized Gram products,
write R=ZZᵀ and C=ZᵀZ, and let A and B be the two graphs of 3s.
Let d be the row degrees, s=Zᵀ1 the column sums and y=Zᵀd. Since
R1=1+4d and ZᵀR=CZᵀ, put

    W = 1 + 4d + 4Rd,      w = 4y + s.

Then W=R²1 and w=Cs. Consequently the fourth Gram moment gives

    ‖W‖² = 1ᵀR⁴1 = sᵀC³s = wᵀCw
          = 24‖w‖² − (1ᵀw)² + 4wᵀBw.

The row neighbor lists determine ‖W‖² and the column neighbor lists
determine w. The symmetric zero-diagonal adjacency B gives an
immediate congruence modulo eight. To bound wᵀBw, within each ordered
degree-type pair repeat each endpoint weight according to its
number of demanded neighbors in the other type. Rearrangement
bounds the dot product of the paired stubs by sorted and
oppositely sorted pairings. Also bound each vertex's contribution
by choosing its smallest and largest available products with
distinct neighbors of each specified type. Only vertices demanding
an edge back to its type are available. The intersection of these
intervals is necessary. The same test applies with rows and
columns interchanged.

Run python3 -B fourth27.py. The exact matrix identity is checked on
32 seeded normalized sign matrices, including weighted adjacency
entries. The interval checks run on every graph on six labeled
vertices with three different assignments of types, giving
98,304 tests. The distinct-neighbor test strictly improves the upper
rearrangement bound in 91,297 of them. These are regression checks.
The proof of the moment identity and intervals is given above.
No order-23 exclusion or Lean certification is claimed by these tests.
