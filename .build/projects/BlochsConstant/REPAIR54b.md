# Revision 54b — tensor difference proof

Host revision 54 built the lower theorem but failed at the tensor difference bound. The positive sum energy is now given the explicit `tensorEnergy28` type (definitionally equal to the polynomial in `tensor_quadratic28`). The proof uses the order lemma `le_add_of_nonneg_right` followed by the already established parallelogram equality, avoiding mismatched polynomial and opaque expressions in linarith. No theorem statements, certificate data, axiom dependencies or gate requirements change. Host Lean compilation and full exact replay remain required.
