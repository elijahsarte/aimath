# One empty exit with two gateways, including vacant ones

OpenAI Codex. Informal strengthening of one_exit.md. Retain its
root, n and holes r,z,w. Each far token needs two gateways, only
one of them necessarily occupied. We settle all cases except when
every far token has exactly the same two gateways a,w.

Choose two gateways per token. As before each token has a live
(occupied) gateway and every live gateway leads to z. Cheap
solutions exclude near tokens. If w leads to an occupied exit,
at most one token can use w since two would solve for five.

If three tokens have distinct live representatives a,b,c, two
already deliver for six. Thus reverse compression forces T binary
with five holes, including r and z. All three representatives are
vacant in T. Otherwise one token transfers at its representative,
reaches z in T, and the other two send two to z in B. Apply the
bypass of one_exit.md to the fourth token with Z={a,b,c,z,w}.
Transfer at its source and use the T path, filling any sole gateway
hole from the corresponding reserved token, or z from two.

Otherwise, unless all live choices coincide, assign one live
gateway per token so exactly two different sites a,b occur.
Fix one token for each and assign the other two arbitrarily.
A mixed assignment exists whenever two sites occur in the union,
since all rows are nonempty. For the following allocation retain
these two sites and, for each row assigned g, either retain the
other site as well if available, or retain w. To justify this
last step when other live sites exist, observe that any third
site must be offered only by the unique token assigned to a
singleton group. Otherwise we could reassign one token from
a repeated group and have three representatives. In this unique
token's row keep just its assigned site. In this situation the
three repeated rows cannot offer the singleton site either, since
the unique token could take the third site. Thus the three repeated
rows all have w.

## Two groups

Two live sites give price six and hence the same binary conclusion.
Both a and b must be vacant in T. The check in live_matching.py
chooses for each g a token to feed g and sends two to z in B
from the other three tokens without the spare at g. Thus a T
spare there solves as above. It tests every multiset of four rows
of types aw,bw,ab admitting both sites, and the special triple aw
with a lone b (also with labels reversed). It uses w only when
at least two rows offer it, hence w leads to z. In the test the
two groups are specified by an assignment using both live sites.

Write u for the fifth T hole. Call a token eligible if deleting it
leaves both assigned sites represented. Each eligible token has
another in its group. If u differs from w and an eligible source
is T occupied, apply the bypass from that source with
Z={a,b,z,u,w}. Proceed exactly as in one_exit.md. The other token
in its group can feed its source through their common gateway
when the T path hits u. The other three include representatives
of both groups for a sole gateway or z.

If all eligible sources are vacant they coincide at u. Choose two
eligible tokens leaving both groups represented (take two of the
triple or one of each double). Transfer both at u and use the same
bypass with u omitted. Two remaining tokens suffice as above.

Finally if u=w select those same two eligible tokens. As in
one_exit.md any bypass using only a,b or z as its sole hole, or
none, solves by transfer at the source. Otherwise single-site
avoidance supplies two internally disjoint prefixes to w in B.
They and a suffix from w give a delivery avoiding a,b,z. The two
reserved representatives deliver again via a,b.

Thus only a common live gateway without any alternative live site
remains. The two-gateway hypothesis then forces the other site w
in every row. The argument also works with arbitrary numbers of
choices by retaining two per token so as to preserve two distinct
live representatives whenever available.
