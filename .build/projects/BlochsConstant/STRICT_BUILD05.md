# Structural05: compilation and warning cleanup only

No mathematical approaches removed and no new global bounds claimed. The same 19 Lean files are retained. The original winding-number principle remains an explicit premise; a missing formalization is not a justification for deleting it.

- Module migration: `module`, `public import`, and `@[expose] public section` in declaration files, preserving cross-file definitions and theorem visibility.
- CompactDomain: `convex_ball c R` (the scalar field is implicit/fixed to real numbers).
- UpperScalar: remove the redundant `norm_num` after `simp only [← pow_mul]` closes the goal.
- StructuralAudit: explicitly normalize the square of 3 in the regression proof.
- ContourInverse: use `dite_eq_left` instead of deprecated `dif_pos`.
- AffineGeometry and StructuralUpper: replace unnecessary tactic sequencing with sequential tactics.
- BranchBarriers: use the linter's suggested `simp at hd`.
- ContourCover and Lower: preserve unused hypotheses, prefix their names with underscores to mark intentional non-use.
- ResearchAudit04: simplify two regression tactic chains which had not yet been checked due to failed imports.
- Build gate: rejects warnings, errors, failed process exits, reported admitted proofs and unexpected reported axioms. Keeps the full diagnostic output. UTF-8 console handling is built into the verifier. Manifest hashes regenerated.

Validation in this environment: archive integrity, source inventory, source-text checks and eight simulated output parser cases. Lean is not installed here; the actual zero-warning build must still be run. No lint rules were disabled. Successful compilation does not discharge explicit analytic premises.
