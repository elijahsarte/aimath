# Gap one by exchanging omissions

Informal consequence of private_marks.md and puncture.md. For k=t+1
and k≥24 the apex exterior is k-edge-colorable under the degree
and odd-set bounds. In fact when some multiplicity exceeds two we
use only degree and triangle bounds. This argument needs review.

Use puncture.md if all multiplicities are at most two. Otherwise
adopt the marks and a,P,W,C,D of private_marks.md at q=1. Write
c for the total ports. Then a≥1 and

    2(a+P+W)+C+D ≤ c ≤ k.

As before include a,P,W in the core. Make the following choice.

* Type II if D>C or if C≤D+1 and D≥3. Include C, leaving D
  private omissions and no ports among the r outside tips.
* Type I otherwise. Include D, leaving C singleton ports outside
  and no missing pairs between core tips and outside tips.

Put h=k−1−r for the number of core tips. In both cases 2h≤k+1,
r≥h−2. In II we have 2r+D≥k by 2h≤k+C−D. In I we have
2h≤k+D−C≤k and K=k−2r+C≤D+2. In fact K≤r. If C≥D+2,
then r≥h+1 and D≤h−1. Otherwise D≤2 and r≥11.

## Balance before choosing stubs

Complete all possible tip edges except the chosen marks, retaining
inside the core also any missing pair needed for the triangle bound.
There is at most one such pair since its ports must total k.
Degrees are safe by the marks. The core has a k-coloring by
private_marks.md with gap k−h≥2. Balance its color sizes by
alternating paths. Each color i with eᵢ core edges can appear on
at most h+1−2eᵢ stubs. This is at most r without further conditions
if h+1≤r. Otherwise h≥(k−1)/2 and there are at least

    h(h−1)/2 − E − 1 + 2a + E ≥ 2k

core edges for k≥24. Indeed every excess port is inside. Thus
each eᵢ≥2, sufficient since h+1−r≤3.

Assign any required number of free colors as distinct stubs per
owner. The total room after reserving r(r−1) loop ends is 2r+D
in II, covering all k parity losses. Finish by the aggregate
splitting of private_marks.md. For I the room is 2r−C.

## Type I parity exchanges

Call a free color not used as a stub at an owner an omission. Let
o count colors with odd omission multiplicity. Since the load of
color i equals h+1−2eᵢ minus its omissions, the parity loss is
o for even k and k−o for odd k. At each tip there are r stub colors.
One may exchange any omission there for any stub color there,
toggling both parities. Balance ensures that no exchange breaks
the load cap.

For even k minimize o. If o>2r−C=k−K≥k−r, an odd color must
have an omission at some tip, since the apex alone omits k−c
colors and k−c≤2r−C by c−C≥2 and 2h≤k. At that tip some stub
color is also odd. Exchange to lower o by two, a contradiction.

For odd k maximize o. If f counts missing core tip pairs, then f≥1
because the positive excess marks all lie in the core in I.
Counting free colors minus stubs gives total omissions

    2h+2f+k−2c+C ≥ K.

Suppose o<K≤r. Some color is omitted at least twice, including
at a tip. If its multiplicity is even, exchange a tip omission
with an even stub (one exists as o<r), increasing o by two.
If odd, the multiplicity is at least three. Exchange with an even
stub, preserving o but leaving a positive even multiplicity and
at least one tip omission on the original color. Apply the preceding
even step. This contradiction establishes the parity budget.

In both parities allocate loops and detach as in detachment.md.
The only partial group in I is the apex. The arithmetic endpoint
checks in parity_exchange.py do not certify graph constructions.
The small gap-one orders and gap zero remain separate problems.
