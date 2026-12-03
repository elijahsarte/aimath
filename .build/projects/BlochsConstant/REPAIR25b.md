# Revision 25b: redundant ring tactic

Revision 25 compiled all 60 Lean files (18,411 jobs), but the strict gate detected three warnings at line 54 of FactorNormalization25.lean. The existing `field_simp [hbn,hcn]` closes the goal; delete the unreachable `<;> ring` suffix. The theorem statement and proof obligations remain unchanged. No linter settings, axioms, mathematical approaches, numerical certificates, or build-gate settings are altered. The next warning-free Lean build must succeed before further research.
