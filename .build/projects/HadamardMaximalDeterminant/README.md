# HadamardResearch — R23 cumulative parity and record variance

Research objective: solve the real ±1 maximal determinant problem, including the Hadamard existence conjecture at multiples of four and exact maxima for all other orders. Immediate concrete target: certify or improve the published order-23 lower record, the first unresolved exact determinant order in Wikipedia/OEIS. Merely proving a finite maximum exists is not a solution.

## Build
Extract the ZIP directly into your chosen project directory (no enclosing root folder), then run:

```powershell
python -X utf8 verify_build.py
```

Python standard library only; use global Python. Lean/Elan, Git and Mathlib are checked. Lean and Mathlib are pinned to `v4.37.0-rc1`, matching Goodman R16. The first build may install missing global Elan/Git and fetch compatible dependencies. No project-local virtual environment or local dependency installation. Shared dependencies live at `%LOCALAPPDATA%\MathGPT\Lean\v4.37.0-rc1\packages` on Windows (or `MATHGPT_LEAN_SHARED` override); `.lake/packages` is a verified directory junction, not a separate installation. Existing compatible Bloch/Goodman checkouts are reused by a one-time copy if necessary. To point to another reusable checkout, set `MATHGPT_LEAN_REUSE` to its project root. Never replace or delete another project's packages. Project-specific build artifacts stay under `.lake/build`. Avoid running multiple first-time setups against the same store concurrently.

The verifier is adapted directly from the actual `GoodmanResearch_R16_Patch.zip` verifier, not a replacement approximation: default two Lean threads, automatic single-thread retry on memory errors, then dependency-aware sequential recovery. `--threads N`, `--offline`, `--sequential-recovery`, and `--check-only` supported. Ordinary proof failures/warnings are never concealed as resource failures. Subsequent revisions preserve caches and don't intentionally rebuild unchanged modules. `verification-build-log.txt` and `verification-status.json` are emitted; send the full log back. `--check-only` never certifies Lean proofs.

## Research tracks
- `Algebra`: exact sign encoding, Gram identities, parity/congruence and finite maximum existence.
- `Construction`: Sylvester product closure; later Paley, Goethals-Seidel, Williamson, Miyamoto and group divisible families.
- `Bounds`: Barba/Ehlich/Wojtas scalar formulas, triple Gram cuts, necessary order, scalar recurrence and order-23 block template.
- `Certificates`: order-23 explicit published witness with exact rational LU factorization. Verify the product and triangular determinants without enumerating 23! permutations.
- `Reports/Audit.lean`: named theorem axiom audits, with standard classical axioms only; forbidden local proof shortcuts fail source scan.

## Status
Lean was not available in the delivery environment. The R03 host build compiled nine modules, including the exact order-23 witness and lower-bound theorem. The full audit failed because of an unrelated recurrence proof and a deprecated import. R04 changes are not yet kernel checked. The exact Python witness determinant and the template sweep are independently checked. No new global determinant upper bound or conjecture solution is asserted. The order-23 global upper proof is the next priority, in parallel with general upper bounds and constructive families. The source-defined `Order23Target` is a proposition, not a theorem. The only theorem of that type takes the missing upper bound explicitly as a hypothesis.

Later revisions: incremental ZIPs of changed/new source and complete manifest, applied over this root. Drive: `MathGPT/Hadamard`.

R02 is an incremental overlay on R01. Apply it without deleting the existing `.lake` directory or shared dependencies, then run the same verify_build.py command. All Lean source headers are changed once for module migration.

R03 repairs the invalid Mathlib notation import, adds a direct-import preflight, and extends two-row Gram minor constraints and the constructive seed. No dependency reinstalls or cache deletions are requested. The same build command applies.

R04 fixes the recurrence monotonicity expression and the deprecated Real import. New modules prove candidates for the determinant lattice, Sylvester powers of two, and a square obstruction for the balanced order-23 template. The existing certificate data and proof are unchanged. Core import changes may invalidate downstream artifacts once; do not delete caches.

R05 fixes the R04 tensor reindexing elaboration using explicit Matrix.submatrix and Equiv.sum_comp. It adds the bordered-binary determinant bridge and normalized three-row Gram minor upper bound. R04 compiled ten of thirteen modules, with no warnings except in the failing Tensor module. R05 is uncompiled locally. Apply over R04; do not delete existing build artifacts.

## R06
Apply over the fully certified R05. New isolated normalization and spectral modules, plus the audit and arithmetic regressions. No dependency changes or cache clearing. R06 Lean compilation is pending.

## R07
Apply over R06. Repair missing local real star-order instance and both warnings. New Projection and Optimal modules use spectral trace bounds for a stronger unrestricted order-23 bound and exact power-of-two maxima. Host Lean certification pending; prior R05 remains the last complete audited build. No shared dependencies or build controls changed.

## R08
Apply over R07. Remove the unused fallback star-order proof and fix the integer distributivity mismatch in the projection trace argument. Add exact binary maximum equivalence and pure-template modular moment certificates. The Python sieve excludes all sixteen above-record square-compatible pure Ehlich partitions, not arbitrary Gram matrices. The general matrix-to-column-profile inverse identity and all sixteen kernel-level finite checks remain open. Only the (5,5,5,8) scalar finite certificate is implemented in Lean in this revision. R08 has not been compiled in the delivery environment.

## R09
Apply over the fully verified R08 build (21 modules, 95 audited declarations, no warnings, exit 0). No changes to previously certified mathematical modules, shared dependencies, or build threading. New ProjectionBlock and TemplateInverse modules, plus 15 independent scalar certificate modules and expanded audit. All R09 Lean sources remain uncompiled in the delivery environment. The new block-projected order-23 upper target is 4475389816602624 (normalized 1067016081); the R08 audited upper remains 4475393650196480 until host verification. The other fifteen conditional template certificates are implemented with exact finite kernel computations; these can be relatively expensive, especially Profile04 and Profile05. The full matrix-to-profile bridge and non-template search remain open. Neither an improved literature bound nor a solution is claimed.

## R10
R09 host build passed all 38 modules and 136 audits without warnings. R10 adds general label-sum inverse/column moment bridge, a complete nonsingular (5,5,5,8) template exclusion proof candidate, and conditional exceptional-pair residual trace budget. No change to the R09 unrestricted bounds until stronger global theorem is compiled. All previously certified mathematical sources preserved. Apply over R09.

## R11
Apply over R10. R10 compiled TemplateBridge (one unused simp warning) and Template5558, but failed ProjectionBudget on two integer numeral elaboration mismatches. R11 fixes these and generates all fifteen remaining concrete matrix exclusions using the R10 proof pattern, with a general relabeling transport. ExceptionalGlobal attempts an exhaustive dichotomy giving normalized upper 1058960404; no new result is certified until the host completes the build and audit. The R09 audited interval remains [662671875,1067016081].

## R12
Apply over R11. Repair parity simplification, missing GramCuts import and deprecated conditional rewrites. Add rank-one boost / full-column-energy dichotomy and aggregated finite template exclusion. New unrestricted target 1039062520 normalized; Lean verification pending. No cache reset or dependency reinstallation.

## R13
Apply over R12. R12 compiled ExceptionalGlobal and TemplateAggregate without reported warnings, but EnergyGlobal failed on seven elaboration/sum/cast errors. R13 repairs those errors, strengthens the unrestricted energy split to normalized 1035123970, and adds the complete sorted-partition scalar lattice classification in thirteen finite chunks. The full template determinant formula and relabeling bridge for arbitrary partitions remain to be proved. All new Lean code requires host compilation and audit; last fully audited bound remains R09. No dependencies, caches, or prior successful mathematical files modified.

## R14 — determinant bridge and record-level pruning
R13 host: 75/75 modules, 219/219 audited, zero warnings/errors, 126.91s, 57 unchanged. Certified global D(23) interval [2779447296000000,4341624607866880], normalized [662671875,1035123970].
R14 adds a rectangular incidence factorization G=20(I+UV) over rationals and applies det(I+UV)=det(I+VU) twice to obtain the exact pure-template determinant formula. Equal block-size lists give fiber equivalences; the sorted positive block-size theorem combines the R13 square sieve and the sixteen audited exclusions. Sorting arbitrary block labels into ascending order is still a separate formal step. The non-template track adds an equivalence-relation versus induced-path/out-of-alphabet dichotomy and an exact record-level projection pruning theorem: E_j>=1047 gives residual trace <=255760, hence normalized determinant <=660238716 (the Lean theorem uses the weaker record bound 662671875). Every above-record matrix has E_j<=1046 and E_j=7 mod 8, hence E_j<=1039. No new unrestricted global upper bound claimed. All R14 Lean proofs pending host compilation, no Lean executable here.

## R15
Apply over R14. R14 compiled NonTemplate without warnings, but TemplateDeterminant failed on an untyped rational sum and an ambiguous rectangular determinant rewrite. R15 repairs those failures, implements occupied-label sorting and equivalence-class reduction, and adds local defect bounds and an exact non-template single-pair perturbation search. R13 remains the last fully audited global interval. New Lean proofs need host compilation.

### Revision 16

Repairs the final monadic list coercion in the pure template determinant formula. Adds a general grouped inverse quadratic identity and an end-to-end Lean proof candidate for an above-record, non-template single-pair edit. All 365 R15 square-compatible cases fall into 72 equal-size-block permutation representatives; exact inverse-column and moment certificates exclude all 72 in Python. These are restricted-family results; arbitrary non-template Gram matrices remain open. No new global upper bound is claimed.


## Revision 17

R16 host: grouped inverse and EditedTemplate01 compiled; determinant formula compiled with one unused simp argument. TemplateSortedUpper failed at sixteen definitional equalities between pureGram23 labels and concrete excluded templates. R17 supplies explicit reflexivity proofs and removes the unused simp argument.

Eight more full matrix-level certificate implementations (R16 representative IDs 2, 4, 5, 6, 7, 9, 14, 15) reuse the compiled grouped inverse proof. These are independently compilable; the remaining 63 representatives have exact Python certificates only. The new RecordTotal module uses T=15I+J, det T=38*15^22 and tr(T G T^T)=225*529+53*S. For S<=86, the normalized determinant upper bound is 662527823, strictly below the known record 662671875. Any above-record sign matrix must have S>=87. This is a conditional pruning theorem, not a global bound. No new Lean compilation took place in the delivery environment.


## Revision 18

R17 host: all eight new edited-template exclusions, the sorted template upper theorem and RecordTotal compiled without warnings; TemplateClassUpper alone failed. R18 fixes the Fin successor order, explicitly types the two finite casts in congrArg, uses a proposition-local let for the Fintype instance and replaces deprecated push_neg.

Eight more edited-template matrix exclusions (IDs 3, 8, 10, 11, 12, 13, 17, 23) are generated from the independently checked R16 certificates. The 17 matrix-level implementations leave 55 other representatives with Python-only checks. RecordAttenuation introduces T=50I-J, det T=27*50^22, tr(TGT^T)=2500*529-77*S. If S>=1585, the normalized determinant ceiling is 662588352, below the record. Since S is the sum of 23 odd squares, S≡7 mod 8. Combined with R17 the proposed above-record necessary interval is 87<=S<=1583. These are conditional restrictions, not a stronger global upper bound. New Lean proofs require host compilation.


## Revision 19

R18 host completed all 100 modules with zero reported warnings or errors and 329 audited declarations. The arbitrary pure-template exclusion is certified, as are the first 17 edited-template representatives and the total Gram interval. R19 adds eight representative exclusions (18,19,20,25,26,27,33,34), chosen by small profile-domain size. All earlier mathematical modules remain unchanged.

SignedDirections transports the certified interval and congruence to every signed row direction s: if a sign matrix exceeds the record, 87 <= s^T G s <= 1583 and s^T G s = 7 mod 8, for every sign vector s. This is a necessary search constraint, not a new unconditional bound. PaleySeeds introduces concrete witnesses at orders 12 and 20 and a general seed-doubling theorem, establishing exact unrestricted maxima for the infinite families 12*2^k and 20*2^k upon compilation. All new Lean claims await host verification; no new order-23 global upper bound is claimed.

Independent signed-direction sweep: 1,682,416 sign-reversal-reduced profiles over all 72 representatives; minimum 199, maximum 1087, no additional exclusion by the certified [87,1583] interval. This is a negative computational result, not a formal completeness theorem.

## R20 deployment
The ZIP contains all changes since R18, including the previously delivered R19 modules. Apply directly over R18 or R19. No dependency directories or setup script replacement are included; the successful Codespaces cache configuration is preserved. R18 passed the clean Codespaces build and 329-declaration audit. R19 and R20 additions await Lean verification. R20 targets the unrestricted normalized upper bound 997670379 (not yet certified).


## R21
R20 local build applied the ZIP commit comment correctly; 110 of 112 modules built, including all eight further edited-template exclusions and SignedDirections. VarianceScalar compiled with seven warnings; VarianceGlobal and PaleySeeds failed. R21 removes the unnecessary tactic combinators, uses a simplified real-valued trace identity and explicit diagonal-to-entry conversion, and rewrites the dependent zero-exponent goal before introducing the witness. It retains all 25 compiled edited-template exclusions. R21 adds an independent refined spectral argument with split 391/10, root cap 163/125, mean loss 171875/1907712, and large-eigenvalue weight 213/374. The exact normalized ceilings are 995418444 and 995315618. The unrestricted refined target is 995418444 (unnormalized 4175087561342976); neither R20 nor R21 global bound is yet Lean-certified. The mixed tensor construction adds exact maximality at orders 240*2^k, pending compilation. No dependency files are replaced. Apply directly over R20.

## R22: parity-sensitive spectral variance (pending Lean compilation)
R21 passed on the user's local host: 115 modules, 383 standard-axiom declarations, no warnings, 195.56 s; certified global normalized upper 995418444. For parity-normalized G, g_ij = 3 mod 4 implies g_ij^2 >= 2g_ij+3; diagonal correction is 480. Thus tr(G^2) >= 2S+12627, and spectral variance >= 2S+460. Since S = 7 mod 8, split at S <= 215 or S >= 223. Low branch T=39I+J, det T=62*39^22, trace(TGT^T)=39^2*529+101S; normalized upper 930863827. High branch variance >=906; split at eigenvalue 447/10, square-root cap 279/200, loss 18120000/121374289, attenuation 4843/9834. Exact normalized ceilings 937913818 and 937785530. Combined unrestricted target 937913818 (3933895678492672 unnormalized), not yet kernel certified. Five new matrix exclusions: representatives 16,21,28,30,37. 30/72 implemented, 25/72 audited, all 72 independently excluded in Python. 5,270,975 independent exact checks (99,936 added), 15 simulated build-flow checks. No dependency changes.

## R23: cumulative delivery over R21 and record-level Frobenius cap
The latest supplied local log repeated R21 (115 unchanged modules, 383 audited declarations, PASS, 142.36 s), with no R22 patch application. R23 includes all R22 changed files, and can be applied over either R21 or R22. R21's certified normalized unrestricted ceiling remains 995418444. R22's proposed 937913818 awaits compilation. R23 adds independent scalar and matrix proofs using variance >=3898, split at eigenvalue 69, square-root cap 1733/1000, mean loss 1949000000/3951253881, attenuation weight 10/33. Exact normalized ceilings 661696954 and 661380369 are both below the record 662671875. Thus squared Gram sum >=16065 excludes an above-record determinant; the sum is 1 modulo 8, giving global cap 16057 and off-diagonal squared sum <=3890. This is a necessary restriction, not an unconditional improvement of R22. New Paley witness of order 28 over GF(27), using ternary coefficients modulo X^3-X-1, and exact maximality family 28*2^k. All new R22/R23 declarations pending Lean compilation; shared dependency setup unchanged.

R23 delivery checks: 5,272,817 cumulative independent exact checks (1,842 additional beyond R22), 15 simulated build-flow checks. Lean is not installed in the delivery environment; no new kernel certificate is claimed.

## R24 — fourth-root spectral deficit

R23 host build passed 126/126 modules and 424/424 audited declarations, with no warnings or errors. The certified unrestricted normalized order-23 ceiling is 937913818. R24 targets 899868107 using a fourth-root AM-GM bound and the parity Frobenius floor, with a rank-one boost for low total Gram sum. Three new edited-template representatives (24, 31, 32) use the audited modular-moment proof pattern; 33/72 are now implemented, 30/72 certified. Apply this incremental patch over R23. Run `python -X utf8 verify_build.py`. New Lean proofs pending host compilation; exact Python checks are not Lean certification.


## R25 — Eighth-root variance and tensor closure
R24 host audit passed 132/132 modules and 447 declarations. R25 proposes normalized global upper 884447039 via parity normalization, low total S<=183 using 32I+J, and high total S>=191 using eighth-root variance >=842. The exact polynomial certificates and rational AM-GM ceilings are in data/r25_spectral.json. For any above-record matrix, Frobenius >=14721 implies a determinant below the record; modulo eight gives F<=14713 and off-diagonal budget <=2546. In parity normalization S<=1039 follows from F>=2S+12627 and S=7 mod 8. General tensor powers of the certified Paley seeds give exact maxima at orders 12^a*20^b*28^c*2^k. New Lean statements await kernel verification; all R24 mathematical modules remain unchanged.

## Revision 26 — weighted pair projection and exceptional-entry budget

R25 is fully certified by the supplied December 6 host build (138 modules, 469 declarations, zero warnings/errors). Its unrestricted normalized upper bound 884447039 remains the current confirmed ceiling. R26 adds a separately weighted projection: scale the row with a selected large correlation by 23, all other projected rows by 13. The exact determinant multiplier is 23^24*13^22. A squared correlation >=361 implies trace <=47280962 and conditional normalized determinant <=613960831, excluding it from above-record matrices. Every off-diagonal Gram square must then be <=289. For parity-normalized matrices, E counts ordered exceptional off-diagonal entries outside {-1,3}; F >= 2*S+12627+32*E, and the R25 Frobenius cap gives 2*S+32*E <=2086 and E<=59 for above-record candidates. Symmetry gives at most 29 unordered exceptional pairs mathematically; the new Lean statement is the ordered count. Edited-template representatives 40 and 41 (both normalized 675000000) receive independent modular-moment proof implementations. No prior mathematical modules changed. New Lean declarations require host verification; the Python and build-flow tests do not certify them.


## R27 — Coupled projected energy and graded exceptional penalties

R26 compiled all 142 modules but failed strict verification on two deprecated `if_false` / `if_true` lemmas. R27 changes them to `ite_false` / `ite_true` without disabling warnings. All other R26 mathematical files are retained byte-for-byte.

For an above-record order-23 sign matrix, set C_i = sum_j G_ji^2 (including the diagonal) and t = G_ji^2 for distinct i,j. Weighted projection with ordinary scale 2 and distinguished scale 3 gives exact trace 1180199 - 92(C_i-529) - 115t; determinant multiplier 23^23*3*2^22. The trace must exceed 1110474, so 92(C_i-529)+115t <= 69724. The corresponding 3:4 scaling gives 207(C_i-529)+161t <= 130629. Together with C_i congruent 7 mod 8, t>=289 implies C_i<=919 and t>=225 implies C_i<=983. These are conditional record-level restrictions, not new unrestricted upper bounds.

For parity-normalized G, E counts ordered off-diagonal entries outside {-1,3}; H counts those outside {-5,-1,3,7}. The pointwise severe penalty is 96 beyond the baseline, so F>=2S+12627+32E+64H. R25 F<=14713 implies 2S+32E+64H<=2086. Since H<=E and S>=87, H<=19 (at most nine unordered severe pairs by symmetry).

Added concrete edited-template representatives 22 and 43 (normalized roots 673750000 and 689062500). The matrix inverse and modular moment arguments reuse the compiled certificate structure. All new Lean theorems require host compilation; no claim of a complete solution.

## R28 — simultaneous general-order and order-23 tracks

General: arbitrary odd-order row parity normalization preserves determinant square; orders 3 modulo 4 admit exact Gram energy decomposition with t=(g+1)/4. Induction over arbitrary lists of orthogonal seed orders proves exact maxima at their products. Order 23: the full lattice penalty sum of t(t-1), including diagonal, is at most 809 above the record. This retains every severity tier. R27 remains the certified baseline until R28 compiles. No general conjecture is claimed.


## R29
Repair list-product induction by rewriting the goal before applying the existing certified constructors, remove the redundant tactic combinator, and separate the diagonal parity penalty at arbitrary orders. At order 23 the diagonal contributes 690, leaving an ordered off-diagonal budget of 119. New proofs await host compilation.


## R30
Remove two unused simp arguments reported by R29. Preserve the exact coupled restriction 2S+16P <= 2086 for above-record parity-normalized order 23, and add the explicit Paley order 44 seed and doubling family. New Lean proofs pending host verification.

### R31 Python-first preflight
Run `python -X utf8 verify_python.py` for exact arithmetic and input integrity only. It does not invoke Lean or write certification status. Full `verify_build.py` shares the exact preflight and retains build-flow and formal audits. Update the manifest hashes for changed Python/data inputs when preparing a revision. The symmetric off-diagonal penalty bound P <= 116 is an arithmetic deduction awaiting explicit Lean formalization.
