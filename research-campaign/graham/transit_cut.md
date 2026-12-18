# Three starting pairs at a transit cut

OpenAI Codex. Informal repair of the last case of suffix_audit.md.
We prove it using n sufficiency, rather than assuming six-site
avoidance. There are five tokens with common routes via A,e and B,f.
Write Z for the vacant nonexit and call A,B,e,f the four marks.
The opposite layer is denoted by D after the reverse compression
argument. The letter B here denotes a gateway.

## Shared transit

Exclude any source-to-root path meeting at most one of the four
marks and Z together unless it meets just Z, as in suffix_audit.md.
Every source therefore has a path avoiding the four marks, and
every such path passes through Z. Fix one suffix from Z to r
avoiding the marks. Two token paths to Z avoiding the marks and
r, with disjoint transit sites, suffice by suffix_audit.md.
Thus in a failure there is a single transit vertex v that separates
all five tokens from Z after deleting the marks and r.

Indeed use the network of twin_bypass.md with five injection edges
of capacity one, unit transit, injection after transit at each
source, and arcs and sink capacity two. No single injection edge
is a cut. A unit transit cut cannot be at any source since the
token there could start beyond it. Hence v is distinct from the
sources and from Z. All paths from a source to r avoiding the
marks must visit v and then Z. A simple suffix Z to r avoiding
the marks cannot revisit any vertex reachable from the sources
before Z in the graph without the marks. Otherwise splicing would
avoid Z altogether.

A price-seven delivery forces D to be the full opposite layer,
and T binary with six holes. They include r,e,f by direct deliveries.
They include A,B since sending all five tokens to either gateway
gives six there and hence three vertically, enough with a T spare.
Denote the last T hole by u.

## A six-hole test in the base

Put one spare everywhere except at r, the four marks and Z. Add
three pairs chosen among the five tokens, with their given sites.
This has mass n, so one delivery exists. View a solution as a tree
of traveling units starting from these pairs. Each arrival can
continue using a local spare, or two arrivals combine to continue.
A spare is usable at most once. To justify this accounting, process
moves in order. At a vertex use a remaining original pair first,
then a spare with an arrival, or two arrivals. Trace only the
ancestry of the final arrival. This gives the stated tree even for
coincident sources. We may assume the directed move support has no
cycle. Subtracting a directed cycle only increases the final stocks,
and a balanced list of moves with acyclic support can be executed
in topological order. Stop on first reaching r.

There are at most three leaves, so some leaf-to-root path uses
at most one merger of arrivals. Each internal hole needs a merger.
By the path exclusion this leaf passes Z and merges there. There is
no merger after Z on that path. The other branch to Z has at most two leaves.

If this other branch contains a mark it can contain only one,
at its sole merger. This cannot be e or f since reaching either
without earlier marks or Z would give a single-mark path by its
edge to r. For A or B replace its incoming subtree by one token
directly to that gateway and use its spare. The other branch and
suffix did not visit that gateway. We now deliver through Z with
two tokens and still have three for the opposite gateway and its
exit. This solves twice in D.

Otherwise both branches use v. Two one-leaf branches would both
require the spare at v. Hence exactly three leaves are used. The
two-leaf branch must merge at v, since the one-leaf branch already
uses the spare there. Thus we have three prefixes to v consuming
disjoint spares, and two v-to-Z paths with disjoint interiors.
Each of the latter avoids all prefix transit sites and the suffix
interior by acyclicity. In D, sending the three tokens to v gives
four there with its spare. Transfer two vertically to v.

## The target layer

If u=Z, transfer one unused token at its source and use any
mark-free path to v before Z in T. This prefix avoids both
v-to-Z interiors and the Z suffix since v separates the sources
from Z. With the T spare there are now four at v. Use the two
paths to send two to Z and follow the suffix in T.

If u differs from Z, it suffices to have a Z-to-r path avoiding
u and the marks. At least one v-to-Z path avoids u internally,
and even when u=v the two vertical arrivals start it. Concatenate
and erase loops to deliver in T.

Suppose instead that u separates Z from r without the four marks.
Return to the original allocation before the two transfers at v.
Send the first three tokens in D along the extracted solution to
Z. Continue from Z to u along a simple mark-free suffix to r.
Transfer at u with its D spare, placing one in T.

Choose one unused token. Its source has a T spare, since u
follows Z on every mark-free source-to-root path. Transfer it at
its source and relay to v, using the T spare at v. Continue via
Z (also occupied in T) up to u. The two arrivals at u now start
the rest of the T suffix. The two layers may use the same prefix sites. All
mark-free prefixes to Z avoid the suffix interior, so none uses
u or the following sites early.
