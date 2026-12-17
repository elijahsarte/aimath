# Correction to the two-bypass argument

OpenAI Codex. Informal audit of twin_bypass.md. The small-set
bypass lemma permits meeting one marked site. That site could be
a gateway, so the asserted avoidance in that note requires extra
arguments. The numerical allocations for the stated bypass endpoints
are unchanged. The following repairs leave one four-hole case open.

## Two common gateways

In the five-hole case of twin_bypass.md, a suffix from either
vacant gateway to r avoiding all other marks would itself solve
the test. Send two tokens there to use the suffix and the other
four through the other gateway to deliver via its exit. In the
four-hole common case with one occupied gateway and one vacant,
a suffix from the vacant one takes two, leaving three through the
occupied one. A suffix from the occupied one takes one, leaving
four through the vacant one.

Hence for these flows the small-set bypass path either reaches
an exit first, reaches r without gateways, or solves by the above
suffix. When testing deletion of a transit site v, the path could
use v alone. In that case deliver directly to r in B and use the
remaining tokens via one common gateway. This justifies the cut
argument in the two common cases.

## Mixed assignments at four holes

Write A,B for the occupied gateways and Z for the vacant nonexit,
with exits e,f. For rows AB,AZ,ZB use the orientations of
one_bypass.py. A bypass meeting only an occupied gateway can
start its suffix with a pair at that gateway and deliver once
more using the other available stock. The same holds for Z if
at least two rows use Z. suffix_audit.py checks this directly on
the 18 mixed multisets, allowing Z to feed any exit it is known
to reach. Only the initial pair at the suffix gateway is spent
before the second delivery, and the suffix avoids all other marks.

With four AB rows and one exceptional row using Z, take the
bypass from an AB row. If Z alone is met, the exceptional token
can enter Z directly to match this arrival. Three remaining AB
rows deliver via A. If A or B alone is met, use an AB token to
start there and three others through the opposite gateway. For
a sole exit hit, one exceptional live offer and three AB tokens
can always match the hit and supply two at the other exit. This
also works if Z leads to an occupied exit. A clean bypass to r
leaves three regular tokens.

## Remaining gap

With five AB rows and Z adjacent to any token, set that token
aside and use the preceding construction. Otherwise take any
source and mark A,B,Z,e,f. A sole A or B hit is settled by
suffix_audit.py. A clean path or a sole e,f hit works directly.
The unresolved possibility is that all such bypasses use Z alone.
Two disjoint prefixes reaching Z without the other marks would
suffice. If either meets a clean suffix from Z, use just that
prefix from the intersection. Otherwise use both for the suffix.
Three other tokens deliver again through A. The five-site lemma
does not supply these prefixes by itself, since adding one transit
site to the marked set would require six.

Consequently the graph-level claims in twin_bypass.md and downstream
two_routes.md are provisional in this remaining configuration.
The case also requires that Z has no adjacent token, and that for
any two tokens some single transit site separates them from Z in
the graph deleting A,B,e,f,r, with the injection convention in
twin_bypass.md. The width and count theorems in Lean have no
dependency on this informal path inference.
