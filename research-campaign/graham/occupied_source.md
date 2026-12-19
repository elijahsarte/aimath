# Correction for coincident transfers above a target spare

OpenAI Codex. Informal supplement to six_vacant.md,
five_concentrate.md, four_spread.md and four_same.md. Two
vertical transfers at the same T spare produce three pebbles,
hence only one onward move. The two-token test at vacant Z
excludes two **distinct sites** with T spares, not two tokens.
We prove the stronger stock restriction separately below.

In each of the four settings the original argument through
vacancy of Z is unchanged. Now r,a,b,c,Z are empty in T, with
two remaining holes. Suppose a Z-only donor site P has a T
spare. Its two packed alternatives go through distinct far
relays R,S and occupied gateways A,B to a,b. Use the column
labels matching any live assignments. A packed alternative
with T spares at relay and gateway can be used by one vertical
transfer at P whenever the remaining donors supply two D units
to the same exit.

* In six_vacant the remaining five horizontal offers suffice.
* In five_concentrate the four remaining Z-only donors plus L
  suffice at either exit. At b send L via A,R,P to S, shortening
  if L=R. This fifth input joins the four horizontal offers at
  their relay stage. P's D spare survives the vertical injection.
  If R also receives any b offers, it may spend a spare on this
  transit, so the rounding argument requires the refinement below.
* In four_spread three horizontal offers and the appropriate
  direct donor suffice at either exit.
* In four_same with both live donors singletons use three
  horizontal and two direct offers at a, or five horizontal
  offers at b.

For five_concentrate, if one of the four b offers goes via R,
then R itself offers b. Send L to R via A (or start at R if
L=R; this last possibility would give L a gateway to b, contrary
to the one-column choice). Count this as the fifth b offer at R
instead of transiting R. If L itself has a direct b offer use
it directly. In the remaining case R has no competing receipt.
No b relay equals P or A. Thus the five inputs always produce
at least three gateway receipts. For a all packed alternatives
use A. At b even if several gateways occur they collectively
give at least two outputs.

Therefore both residual holes must hit the two packed routes.
Neither can host a Z-only donor, since each relay sees an occupied
gateway. All Z-only tokens are at P by the distinct-site test.
This contradicts the spread assumptions in four_spread and
four_same. In four_same with just one live donor seeing Z,
instead note that this donor cannot have a T spare: together
with P it would send two units to Z in T while the remaining
three direct tokens and the reverse route from the other live
donor supply four in D. Thus one residual hole is the mixed
donor and the other must host a different Z-only site by spread.
The singleton live donor and A have T spares and solve vertically
with the four Z-only tokens and mixed donor supplying a in D.

## Five or six Z-only tokens at P

There are two residual holes J on the a route and I on the b
route. When L is present it sees A; if J=R then L=R, since
otherwise L goes vertically via A while five horizontal donors
supply a in D. No path from P to a first exit avoids I,J,Z.
Otherwise send one P token vertically and follow it in T.
The remaining donors suffice at a or b as above and at c by
four direct tokens. The interior of any suffix from its last
blocker to an exit avoids both packed prefixes up to their
respective blockers: an intersection would give a clean path.

Either I or J can receive two T units for at most three P tokens.
For a relay blocker send three to it and transfer twice with its
D spare. For a gateway blocker send one to its relay and transfer
there with its spare, continuing in T to the gateway. Send two
more to that relay to give one D receipt at the gateway and
transfer with the gateway spare. If L is present, J costs only
one P token plus L, by the live transfer of four_barrier.md.
Z costs three P tokens: one vertically at P to reach Z in T,
two directly to Z for vertical transfer. Thus any suffix to an
occupied exit solves. Any two distinct blockers including J
can be supplied simultaneously with at most six P tokens, or
four P tokens and L. The two packed prefixes are disjoint
internally and none of these operations spends the P spare in D.

Use the three-pair base test of four_barrier.md with J left
occupied. The distinct-blocker case is done. If J=A repeats,
three internally disjoint nondirect prefixes supply three T
units by transferring at their first sites. A fourth comes via
L and A, or in the six-token case via two further P tokens
through R and the A spare. This works even if the D spare at
R was spent already. Follow both suffixes in T.

If J=R repeats, send one P token vertically at P and one via
R with its spare to give two T units at R. Use one suffix
in T. The four remaining tokens go directly to R in D (if L
is present at R, its original pair itself contributes two
pebbles there). Use both suffixes in D and transfer at the
exit. This finishes the exceptional stock case.
