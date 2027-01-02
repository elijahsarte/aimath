# Revision 50b — compact polar integrability

Host revision 50 built EllipsoidCover50 and six of seven GreenReferenceWeak50 theorems. The final theorem failed because `Continuous.integrableOn_compact` is not a Mathlib declaration. Use `ContinuousOn.integrableOn_compact` with the compact closed product rectangle and `hw.continuousOn`, then use `IntegrableOn.mono_set` in a single exact term to restrict to the open product. This also removes the extra tactic at line 140. No theorem statement, certificate, axiom dependency, or gate is changed. Host compilation and replay remain required.

API reference: https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/LocallyIntegrable.html#ContinuousOn.integrableOn_compact
