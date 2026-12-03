# Revision 07b

Revision 07 log: WeightedUpper built with no warnings or unexpected reported axioms. CauchyCertificates failed because `rw` could not match pointwise subtraction with a lambda. FinitePrototypes imports CauchyCertificates and was blocked; the root was blocked too.

Explicitly change the type of the Cauchy bound to the definitionally equal pointwise-subtraction representation before rewriting. Only CauchyCertificates changes among the Lean sources; all mathematical statements, existing approaches, strict gate, and mandatory bounds report remain unchanged.

Run the ZIP with Python and --project as usual, without --fresh. No new mathematical claims; Lean compilation remains to be verified locally.
