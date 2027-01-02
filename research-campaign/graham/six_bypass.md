# The third vacant gateway at six holes

OpenAI Codex. Informal argument for E=L=2 and k=0 in six_dense.md.
Call the empty exceptional emitters g1,g2 and exits e1,e2. The
last nonroot hole is a gateway a. Each exceptional group has three
local donor tokens. Its two alternatives must reach the two empty
exits, since every gateway to an occupied exit has a unit after
receipts. A return to its own exit requires an initially vacant
different gateway, necessarily a. Thus a serves both exits. It
has one frozen receipt from the seventh pair at a far source s.
It cannot have more since both exits have an ordinary emitter.

For each donor call the intermediate to a its y, and the other
intermediate its h. This other transfer must reach the opposite
emitter itself, since any other offered gateway starts occupied
and gives price eight. Always y≠h within a donor.

Apply the bypass fact of width_five.md to s and the five nonroot
holes. Obtain a simple path P to r using at most one of them.
A path segment starting at an occupied relay uses its spare if
receiving from a donor. A path starting with the pair at s does
not need the spare at s. Dispatch all original pairs before relays.

## A marked intermediate with an unobstructed suffix

If any y or h on P has no hole except r from there on, take the
last such intermediate m. Send an incident donor through m to r,
say from group one. If some group-two y differs from m, send
that donor and s to a, giving one output to e1. The two remaining
group-one donors supply the other output. If all group-two y
equal m but some group-one y differs, reverse the groups and use
a group-two donor to start the suffix. Finally if all y equal m,
send another group-one donor via its h to g2 alongside all three
direct receipts. These routes avoid the spent suffix.

## A single gateway hole on P

If that hole is g1, send two group-one pairs there and follow
the suffix. The third goes via its h to g2 with three direct
receipts. The other case is symmetric. If the hole is a, send
s and a group-one token via its y to fill a and follow the suffix.
Another group-one token goes via its h to g2 with three direct
receipts. Distinct tokens with different chosen intermediates
exist since equality of every off-diagonal y,h pair forces
equality within the first pair. The preceding case ensures the
suffix spends none of these spares.

## At most one exit hole on P

Call the exit e1, going directly from it to r. If P reaches r
without a hole, omit the final two direct tokens at g1 in what
follows. Fix one donor of group one with intermediates h,y
and a group-two donor with intermediate z to a.

* If h is absent from P, use s along P and send the first donor
  via h to g2 with all three group-two donors direct.
* If h lies on P but z is absent from the suffix starting at h,
  use the first donor through h along the suffix. Send s and the
  second donor via z to a, giving one output at e2. Two direct
  group-two donors give the other.
* If z is on that suffix but y absent from the suffix starting
  at z, use the second donor through z along P. Send s and the
  first donor via y to a, again combining with two direct receipts
  at g2.
* Otherwise y is strictly after h because y≠h. Use the first
  donor through y along P. Use s along the prefix through h
  and then to g2 with all three group-two tokens. If s=h this
  is a direct move.

In each case two direct group-one tokens remain for g1. Their
output combines with the path's arrival at e1. This proves double
delivery. The positional split and off-diagonal inequality are
checked by SixBypass.lean. Exact six_bypass.py checks 52 position
triples and 27,000 relay labelings. The graph proof is informal.
