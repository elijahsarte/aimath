# Five holes, one empty exit

OpenAI Codex. Informal prism lemma. Under the two-gateway condition
of two_exit_width.md, this closes h=5. With no empty exit, every
far token would need two vacant gateways and none could be shared,
impossible with four nonroot holes. With two or more empty exits
use exceptional_f.md and many_exits.md.

Let e be the only empty exit. Among the six tokens at most two
can have a live offer (one via an occupied gateway) or a near
claim, by the seven-pebble budget. Among the remaining at least
four far tokens each uses two of three vacant nonexits. Two such
tokens share a gateway. It must lead to e, and combining their
arrival there with a live offer or near claim costs at most seven.
Thus all six are far and each has two vacant gateways. Select two
per token. Every repeated gateway leads to e. Every four tokens
can deliver through e by pairing arbitrarily and using an
intersection of each pair. Hence D is the full opposite layer and
T is binary with seven holes including r,e.

## Ordinary paths

Call a source path ordinary when its interior avoids the five D
holes. There is no ordinary path to r. No suffix to r starting
at a repeated gateway and avoiding all other holes is possible
either, since two tokens start it and four remain. Even for a
singleton gateway, any ordinary prefix to it from a different
token combines with its assigned token to start such a suffix.
For applications below, if a prefix meets a suffix internally,
splice for an ordinary delivery.

If all three selected gateways are repeated, the two-bypass
argument from twin_bypass.md gives two token paths to e with
disjoint transit, hence a delivery with four tokens left. Indeed
the bypass with the four nonroot holes and one potential cut
site must reach e alone, since the other endings are excluded.
There is at most one singleton gateway. In that case restrict
the argument to the five tokens not using it. Any bypass through
that singleton alone from such a token solves as above.

It remains that only two gateways a,b are selected, so all six
tokens use both. Write Z for the last nonexit hole. The preceding
singleton argument also applies if Z is adjacent to any source
and reaches a shortest-path exit, using that source's token for
Z. We will not need this extra assumption.

There must be a simple source-to-root path avoiding a,b,e and
passing Z. Otherwise use the same flow argument to e, since no
bypass can pass Z alone. Call such paths Q paths. The same flow
now gives two disjoint-transit ordinary prefixes ending at e and
Z. Indeed two to e solve, and two to Z solve by using the suffix
of a Q path (or splicing). Denote the e prefix by P. Extend the
Z prefix by that suffix. The suffix cannot intersect an ordinary
prefix before its terminal since this gives an ordinary route to
r. Thus we have a Q path disjoint from the interior of P except
possibly for its starting site.

## At least two T holes along every Q path

By the same counting as single_terminal.md, a,b are vacant in T,
as is every last predecessor of e on an ordinary path to e.
Write w for the predecessor on P. This is not a source by distance.
Only two further T holes remain.

For any Q path count T vacancies before r, including its source.
Zero suffices by vertical transfer at the source. If the only
vacancy lies strictly before Z, send a token in T up to that
vacancy and another in D along the same prefix to transfer with
the spare. If necessary create the second token at the source x
by sending two other tokens via a to x and using its D spare.
If the vacancy is x itself use the same resources to transfer
twice there.

For a vacancy at or beyond Z use the forced-exit base test of
single_terminal.md with Z in place of f. Reserve the token for
the T path. Among the others there are no two disjoint-transit
ordinary prefixes to e. Thus after excluding a transit site or
one token we can test three tokens with six holes. The shallow
branch must use Z alone among the internal holes, since all other
endings are excluded. This supplies two in D at Z without using
any spares strictly after Z on the chosen Q path. Indeed every
segment before Z in that solution leading to Z avoids the suffix
unless it uses a mark. A branch using a mark has only two leaves
and one merger. If this is a or b, it may approach a suffix site
from that gateway, giving a clean suffix from a or b, excluded.
If it is e, a prefix to e avoiding the cut site contradicts its
choice. If the merger is at the extra cut site the segment still
avoids a,b,e. These arguments apply to intersections with the
suffix strictly after Z. Equivalently, one can always stop the
D solution on first accumulating two at Z and check ancestry.
Transfer at Z if it is the T vacancy. Otherwise continue along
the suffix and transfer at the vacancy using the D spare. Combine
with the T prefix to finish. This reasoning allows two reserved
tokens, just as in single_terminal.md.

## Removing the first vacancy

On the paired Q path the two further holes u,v must therefore
both occur in that order, since w is an internal transit site of
P and cannot be any token source. If u is a source site with at least
three tokens, start the Q suffix at u with two transfers. Repair
the only remaining hole v as before, using the third token for
a D prefix before Z, or reserving two for the forced-exit test.
A source cannot lie strictly after Z since this would give an
ordinary root path. Hence assume at most two tokens start at u.

First suppose u differs from Z. Apply the six-hole base test with
extra hole u and three tokens not at u, excluding the P token.
The short branch meets just e or Z. If just Z, it is a Q path,
which must contain both remaining T holes w,v. The site w cannot
follow Z by splicing with P to reach r. Stop at w instead and
append its edge to e. Thus in either case an ordinary path to e
avoiding u is available. Its predecessor must be w or v. In fact
it cannot meet v before w. If v follows Z on the paired Q path,
splice there to reach r ordinarily. If v is Z this is automatic.
If v precedes Z then any prefix reaching v without w could splice
to the Q suffix from v to give a Q path with at most one vacancy.
A prefix reaching w earlier can simply stop at w. Thus a T path
to w with no earlier vacancy exists.

If u=Z use v as the extra hole instead. It follows Z, so is not
a source. A short branch through Z has to meet w before Z to have
two vacancies. Stop at w. A branch to e has only w as possible
predecessor. Again the T prefix to w is clean.

Transfer the selected token to T at its source and reach w.
The P token follows P in D and transfers at w. Reach e in T
and use the other four via a to transfer at e. This concludes
the informal proof. The associated finite checks concern token
and hole counting only.
