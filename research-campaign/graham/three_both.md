# Concentrated three-token case with both X and Z occupied

OpenAI Codex. Informal completion of three_barrier.md when L
is a singleton and X,Z both have T spares. The case with both
empty is impossible since the two distinct live blockers and
X,Z would require four residual T holes. Keep its notation.

## All live donors become neighbors of X

One X vertical via Z reaches c. In D two X pairs can therefore
not deliver twice at c together with the live donors. No live
token sees Z since such a receipt and a reverse route from one
other token via X would suffice. No packed c route can use an
occupied gateway, since the two X pairs already provide one
delivery via Z. Thus N and L are singletons, while M might
also see B.

For L the packed c relay W must be X. Otherwise send via W
to Z and send M via A,R,X or N via B,S,X, choosing the one
whose far relay differs from W. These two units supplement
the two direct X tokens. The same argument applies to M
if a singleton. It applies to N by using L directly via X
when W differs from X. The only possible nonsingleton M
sees A and B. In that case repeat the argument for N as a
member of the doubled B column. In particular L,N are
adjacent to X regardless of M's status.

## No additional offers of M

If M sees both A,B, L and N are T holes since either can
transfer through X,Z with the remaining three X and one
reverse route supplying c in D. With M over a T spare,
one of A,B must also have a spare. Take this direct route
vertically. Three X plus the other direct token there give
two D outputs. Hence M is the last residual T hole.

Both A and B now have T spares. Send one X vertically and
on to L. Transfer L as well. They continue to a through A.
In D send M directly and N by its packed horizontal a route.
Along with two X tokens through L the three horizontal inputs
give at least two receipts. Thus M also must be a singleton.

## The last spare to restore

All three live tokens are on T holes as above. A must be
empty in T since otherwise the same X,L transfer works.
Thus L=M as sites, and the three residual holes are L,N,A.
The packed path X,S,B,b must meet N. Otherwise one X pair
can go vertically through S,B in T while two X plus one L
give three horizontal offers for B, supplemented by N directly.
Consequently S=N. The three blockers are now A,N,Z.

Every simple path from X to a first exit meets a blocker.
Otherwise transfer one X vertically. If the path uses L,
restore its missing T spare by transferring M vertically.
At a the D supply is at least L directly, two X and N
horizontally. At b it is N directly, two X and L horizontally.
For c simply send two X tokens to Z in D and transfer once
there, then use the T spare at Z. This works also for paths
avoiding L. Any other exit already has its T spare.

Now apply the base experiment of three_barrier.md, leaving A
occupied with N and Z empty. Transfer M vertically at L once
to restore the T spare there. The occupied-exit construction
and all three empty-exit lifts apply unchanged with I=A and
J=N=S. In detail each cost for A is one X via R plus L via A
or three X prefixes plus L via A. A single N output needs N
and one X. A single Z output needs two X. Every combination
fits, and the D spare at L remains available for a prefix
even if R=L. The restored T spare cannot be required by both
a prefix and a suffix because of the clean-path exclusion.
This finishes the singleton-in-doubled-column case.
