# Smaller parameters for Gu's counterexample

Source: Qiyuan (Alex) Gu, [A counterexample to Graham's pebbling
conjecture](https://hexagonmath.org/pdf/2612.02445v1), Sections 2-6.
The construction, disproof and combinatorial reduction are Gu's.
Here we reduce the diameter from 10^32 to 2,683,405,810. This is a
paper proof using Gu's general lemmas, with exact scalar checks in
gu_parameters.py. It is not an enumeration of this enormous graph.

## Construction and use of the reduction

Use the graph H of Section 3 with

    y=15525, n=268340581, L=5n, D=2L, r=n+y-20, large=1774287.

The ground sets P,R,Z have sizes n,y,n-40. Use precisely Gu's
Section 6 family with these parameters. For clarity, every A contains
the distinguished column, and with a=|A|, i=|I| put

    c1=.36y, c2=.64y-21.
    I-type:  i<=c1 and a+i<=n-10.
    II-type: 2a<=n-21 and (i<=c2 or a+i<=y-10).

Allow either type and impose a+3i+2|B|<=r-1. Small triples cover
each incidence and each Z vertex. Two I-type sets together occupy at
most n+2c1 columns and rows, two II-type at most n-21+y, and a mixed
pair at most n+c1+c2 or (n-10)+(y-10)-1 by the common column.
All are at most r-1. There are at most 2^(2n+y) triples. Counting
the paths gives order at most 2+3n+L(2n+ny)+D 2^(2n+y), below
2^536696760, so three times the squared order is below 2^(L-1).

The balance identity n+small+medium=r-1 forces 25 | y, since
floor(9y/25)+floor(16y/25)=y only at multiples of 25. With gamma=793/200,
the broad rectangle gain is 51/2000, so the gain inequality is
51(3y-300)>1180000 and gives y > 15524.8366. The least allowed multiple
of 25 is therefore 15525. The large-set threshold must satisfy
4(1-y/(large-1))>=793/200, so large-1 >= 800y/7. The least integer is
large=1774287, and the next smaller choice 1774286 fails the gamma
inequality.
For these choices the column cap is tight at n=268340581, and n-1
fails it. Thus these parameters reduce the diameter to 2683405810
within the same proof family.

Thus Proposition 3.1 gives a failed placement of 2^(D+1) on the
product with an edge. The two obstructions are the single-triple
price and the two-triple union bound above. To see the quantitative
margin, an increasing solution needs at least 2r units of weight
outside its main pile. The final step inside the second copy can
access at most twice the price, and a final change of copies at
most twice the union size. Both limits are 2r-2. Lemma 2.1
justifies restricting to increasing solutions.

For the factor use Proposition 4.3 and its notation (4.2). The proof
uses the path length condition already checked and arbitrary finite
ground sets. We verify the required savings below, replacing the
numerical lemmas of Sections 5 and 6. All decimals are exact.

## Broad rectangle with fewer rows

Use J,K,U,T,w as in Lemma 5.1. Write l=|J|. Every row has degree
at least two. For some set of i<=c1 rows we claim

    Phi = 3.965T - 3i - w - max(0,i+w-|U|) >= K-l.

If l<=.6y, take the top min(l,c1) rows. When l>0 their fraction
f is at least .6 and Phi >= f(2.97K-4l) >= K-l by K>=2l.
The empty case is immediate.

Otherwise reserve the 60 largest rows of total degree H. Write
m=l-60 and B=K-H. In decreasing order split the rest into blocks
of 40, padding with zeros. Choose 14 uniformly in each block,
independently. The number chosen is at most .35m+14. The selected
degree sum is at least .35B-14H/60, since block ranges telescope
to at most the first remaining degree. A column of degree j<=5
in the remainder is missed with probability at least

    binom(26,j)/binom(40,j) >= 1/2 - 7j/80.

Splitting its neighbors across blocks only improves this bound by
the decreasing successive factors. For j>=6 the right side is
negative. Thus some choice has 2w<=|U|+.175B. For this choice
the combined column cost is at most max(T,.35B+14), using B>=2m.
Consequently the tail alone earns at least

    .35(2.965B-3m)-.93H-56 >= 1.0255(B-m)-.93H-56.

Restoring the head earns at least 1.965H-240, since each extra incidence
can cost at most two in the column terms. The surplus over K-l is
at least .0255(B-m)+.035H-236>0 by m>.6y-60. The total row count
is at most .35y+74<=c1.

## Narrow rectangle

Put rows=c2, a=rows/y, b=773/1588 and b'=1-b. For K>=.1n
choose at most rows rows and at most b n columns to obtain 4e
minus the column count at least K+3y, where e counts incidences
in the rectangle. Up to K=1.4n choose the heaviest rows first and
retain their neighbors up to the cap. The score is at least
3 min(a K,b n). Beyond that breakpoint choose the heaviest b n
columns first, of total degree T, then the heaviest rows on them.
If the selected columns all have degree at least two the score is
at least (4a-1/2)T>=(4a-1/2)(b K). Otherwise the omitted columns
have degree at most one and the score is at least
4a(K-b' n)-b n. Each lower bound suffices at both limiting ends
of its range by the rational checks.

## Applying the rectangles

Follow Section 6 with the large-set threshold set to 1774287.
The algebraic criterion (6.3) is unchanged, since r and the size
of Z have the same offsets. In particular its slack of 18 is retained.

* When X or V is large, take the broad rectangle. Complete its columns
  with X,V and the distinguished point. In Lemma 6.3 the deletion
  count d remains at most i+10 and at most the positive part in Phi
  plus 11. Delete max(d,|F|) cheapest eligible X columns if X is
  large, otherwise d cheapest eligible V columns. The mismatch cost
  plus three times the missed V count is at most 2|V|+d. At most
  y of at least 1774286 candidates are deleted, so four times retained
  incidences is at least 3.965T. Thus (6.3) has slack at least
  Phi-(K-l)+6, and at least 2y columns remain.
*   Otherwise both sets and the distinguished point fit alongside
  b n columns under the II-type bound. If |Y|<2y include Y and
  use independent uniform .63y rows and b n columns, adding X,V
  and the distinguished point. The price cap holds. Each incidence
  contributes at least 4(.63)(.496)>1 in expectation. The other
  contributions cover their costs as well, giving (4.2) in expectation.
* For |Y|>=2y and K>=.1n the narrow rectangle plus X,V and the
  distinguished point gives (6.3), since 3(.63y)+|F|<=3y.
  For K<.1n the neighbor sets fit under the same column cap.
  The sparse argument of Lemma 6.4 applies unchanged: if l>=c2
  the top c2 rows cover the mismatch by 3c2>=y. Otherwise take
  all J, then match unused X columns to unused F rows by adding
  columns or rows up to the permitted cap. The remaining mismatch
  is at most 11+|V|+2(K-l), within (6.4).

This establishes the savings required by Proposition 4.3. Hence
pi(H)=2^D and pi(K2 square H)>2 pi(H). The universal-target results
elsewhere in this directory do not impose a two-pebble condition
on H. Indeed H cannot satisfy that condition at threshold pi(H),
by the one-factor extension argument.
