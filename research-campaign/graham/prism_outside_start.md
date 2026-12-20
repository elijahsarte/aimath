# A vacant gateway with an occupied exit and two empty exits elsewhere

OpenAI Codex. Informal lemma at h=4. Suppose a,b are the
empty exits and Z is the third nonroot D hole. A far token P
at x has only gateway Z, which has an occupied exit d.
Under the packing requirement only for unique shortest routes,
the prism test succeeds. This includes Z having exactly two
exits, whether one or both of them are occupied.

## Outside offers

A second offer to Z combines with P and the spare at d for
price five. Every other far token offers occupied gateways
leading only to a,b. A sole gateway with just one exit would
have three packed paths, requiring all three holes a,b,Z
on distinct paths. The path using Z alone could send a
unit there along at most two edges, since the path has
length at most four. Combine with P and send via d for at
most six. Thus retain one flexible gateway or two ordinary
gateways per far token, and one claim per near token.

Use the d=1 prefix test of prism_double_few.md (there d
counts direct offers). Either all four outside tokens offer
two distinct gateways A,B to a,b respectively, or they
all see one flexible gateway G. In the first case use the
four-hole path argument in prism_four_free.md. Its only
requirement on Z after the reduction is an occupied exit.

## A bypass from an outside donor

In the common G case three outside tokens plus the G spare
can put two on either exit for seven. Thus T is binary with
six holes including r,a,b. Choose one outside token at y.
At least one of y,G is a T hole. Otherwise transfer at y
and follow via G in T to a. The other three outside tokens
put two there in D, matching by vertical transfer.

Use width_five.md from y marking G and all nonroot T holes
except y. This costs at most five marks. Stop at first exit u.

* If G occurs before u, the exit has a spare in each layer.
  Follow the D path to u, using P as the extra input at Z
  if Z occurs anywhere. Transfer at u and solve.
* Otherwise, if Z occurs, follow the prefix to Z. Supplement
  with P and send via d. The remaining three outside tokens
  deliver once via G and a.
* With neither gateway on the path, an occupied D exit gives
  a delivery and again leaves three tokens and G for another.
  At a or b instead transfer at its predecessor. That site
  is occupied in both layers since the exit is the only mark.
  Send in T to the exit and use the remaining three tokens
  via G to match there by vertical transfer.

A transit at x uses its spare separately from P. Tokens at
one outside site can be used separately too. The argument
does not require a path from the exceptional source x itself.

Run python3 -B prism_outside_start.py. The exact test places all
four outside tokens at one site and checks contracted paths
using x,G,Z and two other transit sites in every order
compatible with the tested restrictions. It enumerates local
T holes up to the six-hole budget. The four branches check
3644, 2748, 868 and 512 move sequences respectively, including
the actual transfers and final root stock. The graph reduction
and the existence of the bypass remain informal.
