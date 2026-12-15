# Reverse-cloning certificate for order 23

## Domain

Write D for the square of 2779447296000000. Use the two-seven domain of
`terminals.py`. All matrices are positive definite symmetric with diagonal
23, core fixed, each exterior attachment in its permitted list and
exterior off-diagonals −1 or 3. All square determinants at or above D in
this domain are sought. The derivation of the domain from sign matrices
uses the previous notes and exact scripts.

## Forward map

For a matrix R of determinant W ≥ D take any exterior pair u,v with
R_uv=3. Its complementary matrix H has determinant below D/400 by the
level-one result. Let x,y be the columns to H and write a=xᵀH⁻¹x,
b=yᵀH⁻¹y. Cloning u onto v replaces y by x. The new determinant is
det H times 20(26−2a). It follows from the cloning lemma that if the
columns differ, choosing the smaller of a,b as the source gives a strict
improvement. Attachments remain in the permitted list. Choose a move of
maximum determinant over *all* such ordered pairs. Ties may be broken
arbitrarily. There are finitely many matrices, so repeated strict moves
end at one of the terminal classes.

For exact testing let C=adj R. The determinant after cloning u onto v is

    40 C_vv − 400 (C_uu C_vv − C_uv²)/W.

Indeed C_vv=(23−a) det H and the parenthesized minor divided by W equals
det H by the Schur complement. This proves the formula used to discard a
reverse candidate if a better forward move exists. Equally good forward
moves all pass.

## Inverse move

Now G denotes the result of that move, V=det G, A=adj G. The pair u,v
are exterior twins. A possible predecessor has the form

    R = G + 4(e_v zᵀ + z e_vᵀ),

where e_v is the v-th coordinate vector and z is supported away from u,v,
with changed entries ±1. Write γ=A_vv, e=(Az)_v and f=zᵀAz. The rank-two
determinant lemma gives

    (V−W)V = 16γ f − 8eV − 16e².

The pair Schur complement in G has diagonal 23−a and off-diagonal 3−a,
so its eigenvalues are 20 and K=26−2a. Here a<3 because V/det H>400.
Consequently γ/V=1/40+1/(2K)<1/20. By block inversion, viewing z also
as its restriction to the H coordinates,

    e/V = −xᵀH⁻¹z/K,
    f/V = zᵀH⁻¹z + 2K(e/V)².

Since y=x+4z and maximum forward improvement implies b≥a, substitution
in 8xᵀH⁻¹z+16zᵀH⁻¹z≥0 gives

    (40γ−V) f ≥ 10 e(V+4e).

Combining this with the determinant formula yields

    4(V−20γ) f + 80 e² ≤ 5 (V−W)V ≤ 5(V−D)V.

## Bounding support

For k=|supp z|, Cauchy gives f (zᵀGz) ≥ V k². Since the only absolute
products above 3 are two sevens,

    zᵀGz ≤ k(20+3k) + min(4k(k−1),16).

Also zᵀGz ≤ kL with L the smaller of 69 and the largest row sum of G+J.
The latter bound follows from nonnegativity of G+J and G≤G+J in quadratic
form. An eigenvalue at least 69 would bound V by
69((529−69)/22)^22<D, by monotonicity and AM-GM on the other eigenvalues.
Thus the script's test for k never omits a qualifying support.

## Coverage

A twin class consists of equal exterior rows after changing each diagonal
entry to 3. Any permutation within that class preserves G. It suffices to
choose one ordered u,v per class of size at least two. Enumerate every
permitted replacement attachment of v to the core. In each exterior class
excluding u,v choose an initial segment for the changes, since all subsets
of a given size are equivalent. The sign of each change is forced by the
old entry. For a class with common sign s, representative i and c changes,
the increment of f over the previous partial vector z is

    c(A_ii + (c−1) A_ij + 2s (Az)_i),

where j is a different class member if c>1. This follows by expanding
the quadratic form and using permutation invariance of A. The increment
of e is c s A_vi. The code visits all support sizes allowed by the bound,
then checks the determinant and forward-move inequalities exactly.

A candidate with W≥D is positive definite since its unchanged principal
matrix deleting v is positive definite and the determinant is positive.
The search recomputes W and its adjugate via fraction-free elimination.
Memoization uses only equality of whole labeled matrices already admitted.
All computations are invariant under relabeling, and no uniqueness of the
forward move is assumed. Strict descent in V makes the reverse search
finite. The search counts labeled representatives visited, which can
include isomorphic matrices.

## Exact replay

Run `python3 -B research-campaign/hadamard/reverse.py`. The counts of accepted
representatives at reverse depths zero, one, two are respectively

* 184, 162, 3 for disjoint pairs with cross product −1.
* 70, 87, 1 for disjoint pairs with cross product 3.
* 125, 247, 25 for adjacent pairs.

There are no deeper nodes. Every one of the 904 representatives fails
the exact integer-square test. Consequently a normalized Gram matrix
from a sign matrix meeting the record cannot contain two sevens.
