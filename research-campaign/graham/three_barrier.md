# Three concentrated Z-only tokens and one of X,Z occupied

OpenAI Codex. Informal graph argument in the setting of
three_vacant.md. The three Z-only pairs are at X. Assign L,M
to A and N to B. Require L to be a singleton. M may also see
B or Z, N may also see Z. In particular N cannot see A. Assume
exactly one of X,Z has a spare in T. The prism solves.

Exclude price seven and fix packed paths X,R,A,a and X,S,B,b
with R≠S. The packed alternative of L toward b uses B, say
through V. Write tokens by source, allowing L=M. Use the
binary T test of three_spread.md, including T holes r,a,b,c.
The two remaining holes I,J apart from X or Z must hit
both direct A paths and the direct B path respectively. Indeed
one direct plus three horizontal offers suffice after either
A donor transfers. After N transfers use the five horizontal
offers of three_mixed.md or M directly if it sees B. The
blockers are distinct since L sees only A, N does not see A
and M cannot share N's site. Thus I=A or I=L=M, and J=B or J=N.

## Every path from X to its first exit hits I,J or Z

Suppose there is a simple path missing all three. With a T
spare at X, transfer one X pair vertically and follow in T.
With X empty there, its first neighbor W is far, since the
only gateway at X is Z. Transfer one X receipt using the D
spare at W and proceed in T. In either case an exit occupied
in D is occupied also in T and solves immediately.

At a supply a pair in D by both direct tokens and two X
tokens through R, enough even with R depleted. At b send
N directly. The two X tokens via S and L via V give two
receipts if neither relay was depleted. If M sees B send it
directly instead of relying on the second receipt. Otherwise
we may add a fourth horizontal input from M as follows.
If W=R, only V might have lost its spare since S≠R.
When V=R the three inputs to S,S,V by themselves could give
just one receipt. Send M via A to R as an extra input there.
When W≠R, send M via A,R,X to S, shortening if M=R.
If R=V send to R instead, avoiding use of a competing spare.
In every case with four inputs at the relays and at most
one depleted relay at least two receipts result. The D spare
at X is available even after one original pair transfers.

For c with X empty in T send the remaining two X pairs to Z
in D and transfer once there, then use its T spare for the
second arrival at c. With X occupied in T send those two to Z
and on to c in D. A second D arrival follows the clean path,
starting with L via A,R,X. If this walk meets the clean path
before X, splice at the first meeting and delete loops. The
transit spares are all intact in D, since the first transfer
was at X. In particular no disjoint reverse routes are required.

This proves the assertion. The two packed paths now imply
I=A or I=R=L=M, and J=B or J=S=N. Indeed S cannot equal I
and R cannot equal J since in the far-blocker cases L sees
only A and N does not see A.

## Two simultaneous blocker outputs

Use the three-pair base experiment in four_barrier.md with
holes r,a,b,c,J,Z, thus leaving I occupied. For an occupied
first exit take the suffix from the last blocker. At I=A
put two units in T by L via A with its D spare and one X
receipt via R with its D spare transferred to T. For I=R=L
use L vertically at R and transfer one X receipt there with
the D spare. At J use the same construction with N,S,B.
At Z transfer two X receipts there as one T unit. When Z
has no T spare, also transfer one X token at X and send it
on to Z with the T spare at X. Any of these pairs follows
its suffix entirely in T and solves. The suffix cannot hit
X by simplicity or R before A or S before B when these
relays are not blockers, by the clean path test just proved.

For an empty first exit apply the loss count of four_barrier.md.
There are two disjoint suffixes to lift, starting either at I
and J, I and Z, or twice at I. For I and J the constructions
above fit together with distinct relays and two X tokens.
For I and Z they fit with three X tokens when Z has a T
spare. Otherwise replace one direct receipt at Z by sending
N via B,S,X with the D spare at X, shortening if N=S, then
on to Z. In detail the Z construction now uses one X vertical
at X, one direct X receipt at Z and this N receipt, plus
the third X token for I. The additional D spares B,S,X cannot
conflict with the I construction. All suffixes run in T.

For two outputs from I=A use the three internally disjoint
base prefixes, all nondirect since X sees only Z. Transfer
one X receipt at the first neighbor of each prefix using
its D spare. Continue in T to A. L via the D spare at A
supplies the fourth unit. Finally for two outputs from
I=R=L=M, send three X tokens to R in D. With its spare
these transfer twice. Transfer L,M separately at R as well.
The resulting four T units suffice for both suffixes even
if all three prefixes were repetitions of the same edge.

This proves the one-spare case with a singleton assigned
to the doubled column. See three_barrier.py for the local
transfer and relay balances.
