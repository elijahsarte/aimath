# Closing five holes with two empty exits

OpenAI Codex. Informal extension of single_terminal.md. Keep n
sufficient, eccentricity at most three, and assume two gateways for
each far token. Write e,f for the two empty exits, a,b for the other
nonroot vacancies. A cheap packet means price at most seven.

## Reduction to two groups

Near tokens claim distinct empty exits. Live offers (through
occupied gateways) can reach only unclaimed empty exits. At most
two tokens offer each such exit, through a common gateway when
there are two, since three through one cost seven and two via
different gateways cost six. With j claims at least
6−j−2(2−j)≥2 tokens are far with no live offer. These regular
tokens must use both a,b. Neither can lead to an occupied exit.
If the two exits are both reachable through their union, two
regular tokens can reach either requested exit once. Thus any
claim or live offer would solve for seven. All six tokens are
then regular and twin_bypass.md with suffix_audit.md applies.

Otherwise both a,b lead only to e. No claim or live offer can
reach e. Thus either there is one near claim to f and five regular
tokens, or up to two exceptional far tokens with live offers to f,
and all others are regular. With two exceptions each must use
a or b as well since their live gateway is unique and common.

## Every token has access to a or b

This includes up to two exceptional tokens. The argument of
single_terminal.md works with the following changes.

Any four tokens can put two at e by assigning two to each vacancy
or four to one, since at most two tokens lack a free choice.
If a clean suffix starts at a vacant gateway, two regular tokens
feed it. The remaining four can use either gateway, even the same
one, since its two arrivals spent on the suffix needed no spare.
Thus ordinary paths to r and the two equal-endpoint bypasses still
solve. The six-hole test forcing two arrivals at f after reserving
any two tokens does not require common access to either gateway.

Use that test first. The holes in T include r,e,f and the predecessor
w of e on P by the same transfer argument. Among at least four
regular tokens, some source is T occupied or two coincide, since
only three other holes remain and w is not far. Hence one or two
regular tokens can reach either gateway in T by initial transfer.
A T spare there sends one to e. The four other tokens can give
the second arrival vertically at e. Consequently both gateways
are vacant in T. The rest of single_terminal.md works verbatim
with the four-token allocation just established.

## A lone exception without access

There are five regular tokens and one exceptional token at y,
either near with direct access to f, or far with two live gateways
c,d to f. No ordinary path from a regular source can reach f.
In the near case combine the path with the claim, using only the
spare at y if encountered. In the far case truncate at the first
of c,d encountered, then proceed to f. Use the other for the
exceptional token. In either case four remaining regular tokens
deliver again via a. In particular y is distinct from all regular
sources, and neither a near y nor c,d can occur on an ordinary
regular prefix to e. Also a far y cannot occur there since a
regular token could follow the prefix to y and continue via c.

A clean regular delivery to r leaves four tokens. A clean suffix
from a or b would cost two and leave just three regular tokens.
To rule this out, observe that if this suffix exists then there
is no ordinary regular path to e avoiding its interior, since such
a path plus two tokens via the other gateway would suffice. But
an intersection with the suffix would already give an ordinary
regular path to r, by splicing. Thus no ordinary regular path
to e exists. Apply a unit-transit network from a,b (unlimited
injection) to r avoiding e,f, forbidding a,b as transit. No
single internal site can block all such suffixes. Indeed apply
the bypass at a regular source with marks a,b,e,f and that site
(omit it if it is the source). It must use a or b alone, since
all ordinary endings are excluded. This provides a suffix
avoiding the site, even when omitted by simplicity. Two
disjoint-interior suffixes therefore exist. Start both with
four regular tokens, allowing both through the same gateway.
This proves that no such suffix is possible.

Consequently any two regular tokens have ordinary paths to e
with disjoint transit. This follows by the twin_bypass.md flow
with a,b deleted and e as sink. The bypass avoiding each proposed
transit cut follows since a suffix through either gateway alone
or any other ending would already solve. The two last predecessors
w,w' of e are distinct and vacant in T by single_terminal.md,
since each regular token leaves four other regular tokens.

Now r,e,w,w' are T holes. At least one more hole lies in {y,f}
in the near case or {y,c,d,f} in the far case, since the exceptional
token can otherwise transfer and solve along its T path. These
sites are disjoint from a,b and the regular sources and from w,w'.
If any regular source has a T spare, both a,b must be T vacant,
since four other regular tokens send two to e in D. Thus all
regular sources are then T occupied. Otherwise at most two
regular source sites occur, so at least three tokens start at one.

Use disjoint ordinary prefixes P,Q to e for two regular tokens.
A third regular token has an ordinary path toward e. Stop it at
the first of w,w'. If the regular sources are occupied in T, the
path has T spares up to that point. Transfer the third token there
by starting vertically at its source. Send the corresponding
P or Q token in D to this same predecessor and transfer there.
The two arrivals send one to e in T. The other ordinary prefix
supplies one at e in D and the final two regular tokens through a
supply the second. Transfer at e to finish.

If instead no regular source is T occupied, there may be one
additional T hole beyond a tripled source. The following alternative
uses a spare at a gateway. Both a and b cannot be vacant since at
least one regular source is vacant too. Fix a T-occupied gateway a.
Send two tokens there in D and transfer, reaching e in T. There
remain three regular tokens. One ordinary path to e and two tokens
via b supply the second arrival vertically. This completes the
five-hole two-exit test.

exceptional_f.py checks the token and spare allocations. All
graph hypotheses and path arguments are informal.
