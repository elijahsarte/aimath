# Six inputs at a vacant two-exit gateway and five holes

OpenAI Codex. Informal lemma under the prism test of
three_paths.md. Suppose D has holes r,a,b,Z,Y with a,b
the only vacant exits, Z a gateway to both, and Y any
other nonexit. Suppose all six tokens are far and see Z.
Then the prism test succeeds without any packed paths.

Four tokens via Z give price eight. In a failure T is
binary with seven holes including r,a,b,Z by the argument
of prism_three_free.md. In detail, with a T spare at Z,
a donor over a T spare or two at a single T hole could
start in T and reach a via Z. Four remaining inputs match
by transfer at a from D. Six distinct source holes cannot
fit. And even with Z vacant in T, two donors at different
T spares send vertically and then both to Z. They reach a
and four inputs still match. Thus at most one donor site
has a T spare.

Every path from any donor to an occupied first exit d
uses Y. Otherwise follow it in D, starting instead with
two direct inputs at Z if encountered, and retain four
direct inputs for a second delivery.

## Paths to the two vacant exits

Call a path from a token to first exit a or b clean when
it avoids Z,Y. Two such paths from different tokens with
disjoint transit spares suffice. Follow them in D, then
use the other four via Z for two further arrivals assigned
to the same exits, giving two deliveries. Starting pairs
at any site are separate from the transit spare there.

There must be at least one clean path. Otherwise apply the
width_five.md bypass from each donor marking Z,Y,a,b.
Truncation at the first exit yields a path via Y to an
occupied exit avoiding all other marks. Fix one such suffix
from Y. Seek two paths from different tokens to Y avoiding
Z,r and all exits, with disjoint transit spares. No such
prefix can meet the suffix after Y, since the intersection
would allow a path to an occupied exit avoiding Y. Hence
two prefixes suffice, by following the suffix in D and
retaining four direct inputs at Z. If there are no two,
the injection and transit network of prism_shared_two.md
has a cut of size at most one. After a deleted injection
choose a remaining donor. For a deleted transit at w add
w to the marks unless it is the starting site. The same
bypass gives a prefix avoiding the cut, a contradiction.

On each clean path the predecessor of its exit is a T
hole. Otherwise transfer there with its D spare and reach
the exit in T, matching by four of the other five tokens
via Z. Thus at least one residual hole is a gateway.

## Base experiment

Use the injection and transit network for clean paths,
as in prism_shared_two.md. There are no two such paths
with disjoint transit spares. Choose three initial pairs
and a site J outside r,a,b,Z,Y so that no chosen pair
has a clean path avoiding J internally. A transit cut gives
such J. If one injection cuts the network, take three
other pairs and any eligible J, for example the gateway
above. A transit cut does not prevent starting at J.

Put the three pairs in the base graph with singles off
r,a,b,Z,Y,J. The mass is n. Stop at the first pair on
an exit, using transit_cut.md. It cannot be at a,b since
one of the two arrivals would use just one starting pair,
giving a clean path avoiding J internally. Thus it is at
an occupied D exit d. Replay in D and transfer there, so
d is a T hole. If d were J, the two arrivals would include
a path avoiding Y, impossible.

The single arrival at d in this experiment has a leaf
path with at most one merger, since there are only three
starting pairs. It visits Y and must merge there. Hence
this path avoids Z,J internally. The same conclusions
apply whenever we repeat the experiment with other valid
choices of J and three pairs. In particular there is a T
hole at an occupied D exit independent of further choices.

## A donor at a T hole

The T holes must be r,a,b,Z,d, a gateway A distinct from
Z,Y, and a donor site E. Every clean path ends via A.
Repeat the experiment with J=A. Reserve one E token and
a second E token if available. Also reserve one token at
the sole other source if present. Fill to three reserves
arbitrarily. No other source can occur since it would have
a T spare. The experiment ends at d as before.

Replay and transfer at d. On the selected one-merger path
every site before d has a T spare except possibly E. If
it starts at E, two E tokens were reserved and can start
there vertically. Otherwise transfer at the starting site
with its spare, supplementing at E with a vertical transfer
if E intervenes. This gives the second arrival at d.

## All donors at T spares

They all stand at one site x. Each clean path must pass
through two internal T holes. Otherwise transfer at x and
follow in T. At a sole internal hole duplicate the prefix
in D with another x token and transfer there with the D
spare. Four tokens still match at the exit via Z.

Thus both remaining holes beyond r,a,b,Z,d occur on every
clean path. In particular neither is Y. Name them J,H in
order on one such path. Repeat the experiment with this J.
The first exit is again d. Its selected path through Y
avoids H too. Indeed, H before Y would allow its prefix
to be followed by the clean suffix from H to an empty exit,
avoiding J. And H after Y would allow the clean prefix
to H to be followed by the suffix to d, avoiding Y.
Erase loops in either concatenation.

Thus after replay and transfer at d, a single reserved x
token can follow the selected path in T after a vertical
transfer, giving the second arrival. This proves the lemma.

Run python3 -B prism_five_common.py. The graph proof and
its integral flow and ancestry arguments remain informal.
The exact audit checks 16384 directed graphs compressed
to six sites, with 64 surviving suffix cases. It also
checks 16 reserve paths, six prefix stocks and four exit
assignments.
