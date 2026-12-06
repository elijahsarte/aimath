# R01 research notebook

## Scope and literature baseline
Let D(n) = max |det A| over integer n×n matrices with entries ±1. Normalized values D(n)/2^(n−1) equal the maximum 0/1 determinant of order n−1 (n≥1). The full problem is an explicit determination of D(n), not simply existence of an optimizing matrix. The Hadamard conjecture is the special equality question D(4k)=(4k)^(2k).

### Input-source map (12 supplied PDFs)
| File | Relevant material used / future obligation |
|---|---|
| HadamardTranslation.pdf | §§2–5, Gram determinant induction and equality; §§6–7 tensor construction and divisibility by four. Formalize Gram and tensor identities now; analytic determinant bound still pending. |
| WA35_140256_11371-2_Art96.pdf | Sylvester 1867, §§1–8 inverse orthogonality, normalized forms, disjunctive products; historical classification claims are not assumed. |
| cm12110.pdf | Wojtas 1964 pp. 74–81, Fischer inequality, lemma 1, theorem 1 recurrence, lemma 2 and theorem 2 for order 2 mod 4. R01 proves scalar recurrence and balancing; matrix induction remains to prove. |
| BF01111249.pdf | Ehlich 1964 Math. Z. 83, pp. 123–132, §§2–4 Gram bounds, row sign normalization, congruence and partition. R01 dot-count identity and mod-4 restrictions; future PSD bridge. |
| Galil-DOptimumWeighingDesigns-1980.pdf | §§2–4 four congruence classes, rectangular D-optimality, near-saturated case and computer search. Keep rectangular problem distinct from saturated real target. |
| cucs-068-83.pdf | Galil 1983 technical report §§4–7, block Gram optimization, determinant expression, computational search. Use exact Gram template enumeration rather than unstructured sign enumeration. |
| J of Combinatorial Designs - 2006 - Tamura - D‐optimal designs and group divisible designs.pdf | Theorem 2, corollaries 3–4: rational congruence/Hilbert-symbol obstruction; 7 equal blocks may attain Ehlich bound only for restricted parameters, smallest possible n=511 in the paper. DDS constructions future track. |
| 1-s2.0-0012365X96000350-main.pdf | Cohn 1996 Theorems 1–3, fourth-root lifting and sum-of-two-squares obstruction; distinguish real and complex extrema. Future block-realification module. |
| 2503.11114v1.pdf | Nuñez Ponasso 2025, §2 generalized Barba bounds; §4 Gram enumeration and extension bounds; §5 Turyn lifting. Future generalize branch-and-bound certificates. |
| 09075192x.pdf | de Launey–Levin 2009, Theorems 1 and 3, Proposition 2, submatrix constructions and expected Gram determinant; future complementary minor and Cauchy–Binet lower bounds. |
| View of A Survey of the Hadamard Maximal Determinant Problem.pdf | Browne et al. 2021, §§2–7 Hadamard, Fischer, Paley, Barba, Ehlich–Wojtas, Ehlich block model; constructive lower bounds. |
| A003432 - OEIS.pdf | Normalization and known 0/1 sequence; n=22 zero-one value is uncertain, while n=21 established. Treat as comparison data, never axioms. |

Scanned PDFs were reviewed through available page images; some later scanned pages were not individually transcribed. No claim of complete line-by-line formalization or translation.

## External literature
- Wikipedia, https://en.wikipedia.org/wiki/Hadamard%27s_maximal_determinant_problem : exact maxima through sign order 22; missing Barba/Ehlich references summarized; block counts and Cohn/Tamura conditions. Wikipedia's 0/1-normalized convention is not the raw integer determinant.
- Orrick, Solomon, Dowdeswell, Smith, *New lower bounds for the maximal determinant problem*, arXiv:math/0304410, p. 4, https://arxiv.org/pdf/math/0304410 : source of actual order-23 matrix in R01; exact determinant 2^22·3·5^6·67·211. Source was inspected including page image. The matrix is row-pivoted and, if needed, row-sign-flipped in the Lean certificate; determinant remains correct in absolute value.
- Egan, Kotsireas, London, Ó Catháin, *Recent progress in the construction of Hadamard matrices*, https://arxiv.org/abs/2610.27175 (2026): independent analysis of newly announced orders including 668 and further constructions. Old 668-first-open statements in 2025 papers are historical. The all-orders conjecture remains unresolved. Do not conflate these advances with solving order 23.
- ProofAtlas order-23 summary https://www.proofatlas.ai/collaboration/hadamard-maximal-determinant-order-23/ reports stronger upper bound 699323635 in normalized units. Primary proof of that refinement not yet reconstructed. Record baseline [662671875,699323635] is external, not Lean certified. Classical six-block template alone gives floor 711034613, distinct from that refined upper bound.

## Research agenda and actual R01 reductions
1. Upper bound: use Hadamard/Fischer-Schur complement determinant bounds; prove positive definiteness of principal submatrices and establish Wojtas recurrence. Scalar closure proved in source. For 2 mod 4 exploit parity partition and equal-block balancing. For 3 mod 4, normalize row signs, exploit Gram entries ≡ n mod 4, then apply exact branch and bound on principal Gram extensions using determinant and Schur complement. Add integer square and rational congruence sieves. R01 adds triple cut constraints valid for all Gram matrices, complementary to PSD; all sign triples satisfy g12+g13−g23≤n. Permuting and independently negating rows gives the other three triangle inequalities. Next step: combine bounds on prefixes with the record determinant to eliminate Gram prefixes; do not assume all optimum matrices have exact Ehlich template.
2. Order 23: record lower witness already supplied and checked in Python; Lean rational LU factorization checks the equality with the real integer determinant via Int.cast_det. Future upper proof must exclude EVERY sign matrix scoring above record. The conditional `order23_solution_of_upper` makes the gap explicit. It is not enough to optimize the block-template family. Search for an improved witness in parallel via exact cofactors, normalized sign matrices, and local search; all discoveries require exact integer certification.
3. Construction: tensor closure and necessary order restriction start the all-orders track. Establish Paley prime-power families using finite-field quadratic character sums, then combine with block arrays, supplementary difference sets and published new construction witnesses. A finite list of verified orders is not the universal conjecture.
4. Arithmetic exclusions: extend square obstruction and necessary row congruence to full equality classification and Tamura rational equivalence constraints. A determinant being a square is necessary, not sufficient for integer sign Gram realizability.
5. Exact 0/1 equivalence: Python verifies normalized cores exhaustively for orders 0–4; Lean all-orders row-subtraction determinant bridge and normalization remain to be formalized. This will reduce search from 2^(n²) to 2^((n−1)²) before symmetries.
6. Near-extremal and complex paths: prove Cauchy–Binet expected minor determinant, complement identities, and Cohn/Turyn realification. These provide lower bounds, not a replacement for upper optimality.

## Baseline formulas (literature, not certified R01)
- D(n)^2 ≤ n^n; equality iff real Hadamard.
- n odd: D(n)^2 ≤ (2n−1)(n−1)^(n−1).
- n=2 mod 4: D(n)^2 ≤ 4(n−1)^2(n−2)^(n−2).
- n=3 mod 4: Ehlich template with block sizes k_i gives (n−3)^(n−s)∏(n−3+4k_i)·(1−Σ k_i/(n−3+4k_i)); analytic theorem establishes appropriate maximization, not included as an admitted premise. For n=23 the balanced 6-block template gives 2^44·3^2·5^12·675^2·505.

## Verification requirements
No `sorry`, admitted goals, user axioms, native decision shortcuts, or unsafe proofs. Exact rational checks are separate from kernel verification. The audit uses only standard Lean foundational axioms. On each returned build log, repair warnings/errors first, preserve verified results and work on upper + lower + construction tracks, then report actual certified global results separately from literature or candidates.

## R02 — failed-build repair and parallel research
- R01 loaded all of Mathlib, producing private-artifact allocation failures. Use targeted public imports and module-mode files; expose shared definitions. All project Lean sources change once for the migration, then incremental builds resume.
- The Barba square obstruction needs modulo 8, not modulo 4: n=3 mod 4 gives 2n−1=5 mod 8, whereas squares are 0,1,4 mod 8.
- Exact LU certificate uses kernel reduction (`decide +kernel`), not native evaluation; the matrix, factors, triangular determinant identity, and integer cast bridge are unchanged.
- Odd-order row normalization, the five-row pentagonal cut, and squared-determinant sign invariance add independent Gram feasibility tools. Combining these with determinant prefix bounds remains future work.
- R01 compiled Core, Maximum, Parity, Tensor, GramCuts, and Order23Data on the user's host, with warnings. R02 is not kernel-built in the delivery environment; no improved unconditional determinant bound is claimed.

## R03 — import repair and quantitative pair restrictions
R02 stopped at `Mathlib.Data.Matrix.Notation`, before any project proofs were elaborated. The pinned repository has `Mathlib.LinearAlgebra.Matrix.Notation` (https://github.com/leanprover-community/mathlib4/blob/v4.37.0-rc1/Mathlib/LinearAlgebra/Matrix/Notation.lean). Use this path and explicitly import determinant basics and finite-set maxima; preflight all direct Mathlib paths against the installed shared checkout. Preserve the narrow imports and module migration. No change to the parallel fallback or dependency location.

The odd-order pair determinant bound follows from a nonzero integer inner product: every principal two-row Gram minor has determinant n²−g² ≤ n²−1. For n ≡ 2 (mod 4), rows of equal negative-count parity have g ≡ 2 (mod 4), so the corresponding minor is ≤ n²−4. These are local constraints, not an unrestricted determinant bound. The next analytic step remains Fischer/Schur lifting of these and higher-order minors. Add the explicit order-two tensor seed and prove the finite maximum function exists; neither resolves the conjecture. The order-23 certificate and numerical baseline are unchanged pending actual Lean elaboration.

## R04 — successful witness compilation, determinant lattice and construction
The R03 host build compiled nine of twelve project modules. The exact order-23 certificate compiled in 32 seconds; this includes the integer determinant, sign witness, score and unconditional lower bound on any maximum. The whole build and named axiom audit did not complete. The only remaining reported proof failure is in the recurrence: `add_le_add_right` uses the opposite operand order at the pinned version. Use `add_le_add` with `le_rfl` to avoid operand-order conventions. Replace the deprecated real-number import with the exact path in the warning, checked against the pinned source. No changes to the working LU source or data.

The determinant lattice proof uses the identity x=1−2 bit(x) for each sign entry. Leave row 0 unchanged and replace every other row by half its difference with row 0. The determinant equals 2^(n−1) times the integer determinant of the resulting matrix. This is valid for arbitrary sign matrices, not just normalized ones. The new source also proves sign-validity of the bordered binary encoding; the full all-orders binary-core determinant equivalence remains open in Lean. The row-addition and scaling lemmas were checked against the v4.37.0-rc1 source.

For the order-23 block template with sizes (3,4,4,4,4,4), the scalar determinant equals 8894085385420800000000000000000, congruent to 7 modulo 11. Since 7 is not a quadratic residue modulo 11, this cannot be the determinant of any integral square Gram matrix. The source contains an exact rational-to-integer square obstruction and Gram determinant corollary. The Python sweep finds 894 of 1255 partitions above the published record; only 16 have normalized determinant a perfect integer square, the largest normalized root being 703125000 for (1,1,1,5,5,5,5). This is only a sieve for exact templates, not an upper bound on all Gram matrices. A non-template Gram matrix may beat all square-compatible exact templates. The analytic bridge, and a general certified exclusion of near-optimal Gram matrices, remain essential.

Construction: transport the existing tensor identity across a finite-index equivalence, then double repeatedly starting at the order-one matrix to obtain an explicit existence theorem at all powers of two. This does not establish the all-orders conjecture. Independent checks cover the row factorization, template sieve, and Sylvester matrices through order 64. The R04 source has not been compiled in the delivery environment; no new global upper bound is claimed.

## R05 — tensor repair, binary determinant bridge and sharper three-row restrictions
R04 compiled Core, Maximum, Parity, Divisibility, Arithmetic, BlockModel, GramCuts, Recurrence, Order23Data and Order23. No reported warnings outside Tensor. Its failure was a rewrite against an anonymous function where Matrix type inference at implicit transparency failed; use the typed `A.submatrix e e`, a direct finite sum equality using `Equiv.sum_comp`, and the existing Gram diagonal identity. Fix redundant sequential focus in the order-one seed. The mathematical claims in those ten modules have been elaborated on the host; full project audit is still outstanding.

Upper track: for a symmetric three-row Gram matrix with diagonal n and off-diagonal correlations a,b,c, its determinant T is n³−n(a²+b²+c²)+2abc. If |a|≤n then n(b²+c²)−2abc = ((n−a)(b+c)²+(n+a)(b−c)²)/2≥0; hence T≤n³−na². At n≡3 mod4 after even-row normalization all three correlations are 3 mod4. Unless all three equal −1, some has |a|≥3 (permuting variables as needed), so T≤n³−9n. The all-minus-one triple gives T=n³−3n−2, which dominates for n≥1. At n=23 this local upper bound is 12096, compared with the diagonal-only 12167; a triple with at least one exceptional correlation has bound 11960. These are three-row Gram bounds, not full determinant bounds. Need Fischer/Schur determinant lifting and stronger multi-block constraints for the global upper track.

Lower/constructive track: for every binary core C, the bordered sign encoding has determinant 2^n det(−C) and score 2^n score(C). The proof reuses the now-compiled differenceCore factorization and expands the first column, which has only one nonzero entry. The reverse normalized representation of arbitrary sign matrices still needs row and column sign normalization and a score-preserving bridge. Also reduce any global order-23 upper certificate to a bound on the integer differenceCore score of 662671875, using the compiled all-orders lattice. This does not itself establish the upper certificate. The order-23 witness remains unchanged.

Independent scalar enumeration checks all congruence triples at orders 3,7,...,63 (including non-realizable triples), and checks reindexing of Sylvester matrices through order 32. Existing exact binary-core checks are retained. The pinned determinant expansion and negation lemma signatures were verified from Mathlib v4.37.0-rc1. R05 kernel compilation not available locally; do not interpret the tests as kernel certification. No new global upper or lower record claimed.

## Revision 06 — 2026-12-03
R05 host build passed: 15/15 modules, 63/63 audited, 23.26 seconds; ten unchanged artifacts. R06 adds two separate modules.

**Reverse binary reduction.** Set s_i=A_i0 A_00 and t_j=A_0j. The matrix diag(s) A diag(t) has positive first row and column, identical determinant magnitude, and sign entries. Its interior yields a binary core of one smaller order. The universal binary and sign upper-bound problems are equivalent with scaling 2^n. This is an unrestricted equivalence, not a template search.

**Spectral global upper bound.** Use the positive semidefinite real Gram matrix G, its nonnegative eigenvalues, trace n², and determinant equal to the squared original determinant. AM–GM gives det(G) ≤ (trace(G)/n)^n = n^n. Combined with the verified determinant lattice this gives D(23) ≤ 2^22 * 1089457290. This is weaker than the known Ehlich bound and not a novel mathematical result. The new Lean proofs are not yet host-compiled; the API names were checked using public Mathlib documentation, not the exact pinned source for every new import. No claim of improved literature bounds.

Next: develop Fischer/Schur-complement determinant decomposition to turn the existing principal-minor constraints into full-matrix bounds; prove sharper Barba/Ehlich-Wojtas cases and investigate the residual order-23 Gram search.

## R07 — projected trace bound and exact infinite family
R06 host compiled normalization, with a redundant change warning; Spectral had a missing StarOrderedRing real instance and an unused simp argument. Use a local instance from RCLike.toStarOrderedRing (fallback constructs it using real square roots), preserving standard real order and existing imports. Remove both warnings, not linter settings.

For an odd positive order m, set c_0=0 and c_i=<A_i,A_0> for i>0. Define B_i=m A_i-c_i A_0. Integer row operations and row scaling give det B=m^m det A. The squared row norms are m^3-m c_i^2. Each c_i for i>0 is odd, so trace(BB^T)≤m(m^3-m+1). Applying the real PSD trace bound gives m^(2m) det(A)^2≤(m^3-m+1)^m. For m=23, the determinant lattice yields floor(sqrt(12145^23)/(23^23 2^22))=1067016995, or raw upper 4475393650196480. This is a 2.06% improvement over the classical lattice bound, but weaker than the published Ehlich bounds. The new upper is a pending Lean proof target, not a certified result until host build.

Constructive track: combine the compiled Sylvester existence theorem with the unrestricted spectral inequality to establish that any orthogonal sign witness is maximal and that D(2^k)^2=(2^k)^(2^k). This targets exact maxima of an infinite family, not the general Hadamard conjecture.

Next: multi-row projection and Fischer/Schur bounds, sharper arithmetic restrictions and the full non-template order-23 search. No new literature record claimed.

## R08 — modular moment separation of pure Ehlich templates
R07 host compiled the unrestricted spectral bound and exact power-of-two maximum module, but emitted warnings; the projection trace proof failed at a sum of constants because simplification distributed multiplication only on one side. R08 uses `simp [mul_sub]` consistently, removes unreachable fallback tactics, uses an ordinary local proof-valued instance declaration, and removes the redundant `all_goals`. No warning suppression or cache clearing.

For a pure Ehlich template of order 23 with block sizes k_i, G=D-J with D block diagonal and blocks 20 I+4 J_{k_i}. The determinant is nonzero for the above-record cases. For a realizing sign matrix A, each column x must satisfy x^T G^{-1} x=1 (since A^T (AA^T)^{-1} A=I). Let s_i be the sum of entries of x in block i, d_i=20+4 k_i, L=lcm(d_i), a_i=L/d_i and W=L-sum(k_i a_i). Sherman–Morrison gives

    23/20 - sum(s_i^2/(5 d_i)) + (sum(s_i/d_i))^2/(1-sum(k_i/d_i)) = 1.

The equivalent cleared equation is

    3 L W - 4 W sum(a_i s_i^2) + 20 (sum(a_i s_i))^2 = 0.

Each s_i lies in {-k_i,-k_i+2,...,k_i}. The column feature vector is (1, s_i s_j for i<=j), with i-major lexicographic ordering. Summing features over all 23 columns gives a target vector with first entry 23, diagonal entries k_i(20+3k_i) and off-diagonals -k_i k_j. Over F_3, find a separating functional annihilating every admissible feature vector but not the target vector. Every one of the sixteen square-compatible partitions above the witness has such a certificate. `data/order23_template_moments.json` stores each separating functional and nonzero target residue; `tests/template_moment_checks.py` checks all admissible profiles and each target residue with exact integer/rational arithmetic. This excludes the pure Ehlich template family above the record in the independent computation only. Non-template Gram matrices are not excluded, and the analytic bridge from arbitrary Gram matrices to a finite complete search remains missing.

Lean work: `block_sum_moment` connects row block aggregates with column second moments; `modular_moment_obstruction` is the abstract soundness theorem for certificates. `profile5558_modular` checks the scalar profile congruence for one small partition by kernel reduction; `profile5558_no_moments` combines it with the necessary diagonal and cross moments. This partition-specific statement assumes the inverse profile equation, which is not yet derived in Lean from a realizing matrix. All new theorems remain pending host compilation. The two new `BinaryMaximum` theorems connect attained maxima in both formulations, strengthening the R06 universal upper equivalence.

Next: formalize the inverse profile bridge and all remaining finite separating certificates; build a complete non-template branch-and-bound argument rather than treating an exact-template sieve as a global upper bound.

## R09 — residual Gram determinant split and full scalar template certificate set
R08 host verification passed: all 21 modules and all 95 audited declarations, no warning or error output. The certified order-23 determinant interval is [2779447296000000,4475393650196480] (normalized [662671875,1067016995]). This is the verified baseline.

### Unrestricted upper track
For odd order m>1 project all but row zero away from row zero and multiply each row by m, as in R08. The resulting B has det B=m^m det A, row-zero squared norm m^3, and exactly zero correlations between row zero and every other row. Its Gram determinant is therefore m^3 det C, with C the Gram of the rectangular tail matrix. C is PSD; every diagonal entry is at most m^3-m. AM–GM on only the m-1 residual eigenvalues gives

    m^(2m) det(A)^2 <= m^3 (m^3-m)^(m-1).

Thus D(m)^2 <= m (m-1/m)^(m-1). At m=23 the integer-lattice floor is 1067016081, 914 normalized units below the R08 bound. This is a small improvement and still far weaker than the literature Ehlich bound. Its significance is the exact block determinant split: a reusable step toward larger orthogonal blocks and multi-row Schur complements. It is not a claim of a new literature record. `ProjectionBlock.lean` contains eight proof declarations, including the generic bound and order-23 exact rounding.

### Arithmetic and certificate track
For all sixteen square-compatible above-record pure templates with block labels b(i), define an integer scaled inverse K by

    K_ij = L W [i=j] - 4 W a_b(i) [b(i)=b(j)] + 20 a_b(i) a_b(j).

Exact multiplication gives G K = 20 L W I; each of its 8464 entries over the sixteen candidates has been independently checked. `TemplateInverse.lean` proves a generic transport theorem: if A is nonsingular over Q and (A A^T) K = t I, then A^T K A = t I. Its column diagonal expansion yields the exact quadratic constraint; the sign-block-domain lemma proves all sign block sums are 2x-k with x in Fin(k+1). These generic lemmas apply to non-template Gram matrices as well. The full assembly connecting each realizing matrix, its block sums, and the explicit profile equations/moments still needs Lean proof.

The other fifteen conditional scalar modular certificates are now implemented in separate Lean modules `Certificates/TemplateProfiles/Profile01` through `Profile15`. Each uses the exact coefficients from the R08 JSON, a finite quantified profile domain, and kernel computation with prefix case splits (remaining domain <=1500 per branch). The no-moments theorem in each file uses only the nonzero weights and the corresponding necessary moments. Together with R08's 5558 lemma this gives 16 conditional finite obstructions, pending host compilation of the new fifteen. Independent Python tests check all 386070 finite-profile modular implications, all scaled inverse matrix identities, each admissible quadratic form, and the general residual Gram identities. These are not substitutes for kernel verification. The largest two profile sweeps are computationally expensive; the independent certificate modules allow incremental rebuilding and the existing memory-failure fallback.

### Remaining gap
The project has no proof that all above-record Gram matrices are pure templates. Full unrestricted order-23 optimality requires stronger upper bounds and a complete non-template exclusion. Even the pure-template scalar exclusions need the explicit matrix-to-profile realization bridge to be assembled in Lean. Continue multi-row Schur projection, spectral variance/Barba–Ehlich and non-template branch-and-bound tracks. No new theorem is reported as certified until actual host compilation and axiom audit succeed.

## R10: Matrix bridge and conditional residual bound
R09 host build completed in 181.96 s with zero warnings/errors and 136 audited declarations; normalized unrestricted interval [662671875,1067016081]. R10 introduces labelSum, a weighted regrouping proof, labelInverse quadratic identity, rational-to-integer scaled inverse transport, and sign-block domain/moment identities. The full matrix exclusion candidate for the (5,5,5,8) template uses the previously certified scalar obstruction, not an assumed profile. Nonsingular realizations alone suffice for above-record exclusion. Other fifteen full bridges are not yet implemented. In parallel, a residual trace budget yields the conditional bound 1058960404 normalized if the second row correlation with first has square >=9. This is useful as a branch bound; cannot be reported as unrestricted. No published-bound improvement asserted. New Lean code is not locally compiled.

## R11 — full candidate Gram exclusions and unconditional exceptional dichotomy
R10 host: 40/41 project artifacts available, 2 updated and 38 unchanged; no complete audit. TemplateBridge and Template5558 compiled, with one unused simp argument in the former. ProjectionBudget failed because the integer cast `(↑22 + 1)` was not rewritten to 23 by linarith/rw. R11 changes these expressions explicitly to integer numerals and removes the unused simp argument.

Fifteen separate `Certificates/TemplateMatrices` modules now construct canonical block-label Gram matrices and integer scaled inverse certificates and derive the previously audited scalar profile equations and all required aggregate moments from actual sign matrices. Each uses the same proven R10 bridge structure, without assuming profile hypotheses. `TemplateRelabel` transports the exclusion under arbitrary reindexing. Thus all sixteen above-record square-compatible candidates have matrix-level proof implementations (one compiled in R10); the other partition/determinant square-sieve completeness implication is independently checked in Python but not formally assembled, and arbitrary non-template Gram matrices remain unresolved.

`ExceptionalGlobal` makes the R10 conditional bound unconditional by exhaustive dichotomy. If some off-diagonal correlation has square >=9, move that ordered pair to the first two indices by simultaneous row and column permutations, which preserve determinant. Apply the repaired R10 conditional bound. Otherwise normalize every row to even negative count, preserving determinant square and correlation squares. Parity gives all off-diagonal Gram entries -1, diagonal 23. The resulting G=24I-J has determinant 24^22: multiply by K=I+J to get 24I and use the rank-one determinant identity det K=24. Thus the complementary branch lies far below the same target. This yields a proposed unrestricted upper 4441601858338816 (normalized 1058960404), strictly stronger than the R09 project bound but still weaker than published Ehlich bounds. Exact arithmetic and all 506 ordered-pair permutations independently checked. New Lean proofs remain uncompiled locally.

## R12 — complementary total-energy bound and combined template certificate
R11 host build compiled all 15 additional matrix exclusions, the relabel transport, the repaired projection budget and template bridge. ExceptionalGlobal failed on the row-sign normalization proof and missing GramCuts import; deprecated conditional rewrite names generated warnings. R12 fixes these with explicit restricted simplification and the missing import. Last fully audited global bounds are R09.

For the parity-normalized order-23 matrix B, let S=sum_{ij} G_ij and E_j=sum_i G_ij^2. Every correlation x is 3 mod 4 and satisfies x² >= 2x+3. The diagonal adds a further 480, hence 2*sum_i G_ij +549 <= E_j. If all E_j<=578 then each column sum <=14, and S<=322<=333. Otherwise permute a high-energy column to the initial row/column, obtaining off-diagonal squared correlation sum >=50. The residual Gram trace is then <=266524, and exact scaled AM-GM gives normalized bound 1039062520. In the low-total branch take T=92I+J. Its determinant is 92^22*115 and trace(T G T^T)=92²*529+207*S. Exact scaled trace AM-GM with S<=333 gives normalized bound 1038971305. Both branches imply unrestricted normalized bound 1039062520 (4358144083886080 before normalization), pending kernel compilation. The choice of 92 and 333 is an exact numerical search choice, not a claimed optimal parameter set. The bound is weaker than the published Ehlich bound.

TemplateAggregate collects all sixteen matrix exclusions with arbitrary simultaneous relabeling; this is a finite list only, not a proof of partition-sieve completeness or non-template exclusion. All existing certificate source files are unchanged. Independent Python tests cover integer transformations, branch inequalities, scalar energy domains and exact lattice rounding; new Lean modules remain uncompiled in delivery environment.

## R13 — exact lattice partition classification and tighter energy split
R12 host log: ExceptionalGlobal and TemplateAggregate built without reported warnings; EnergyGlobal failed. Repair explicit matrix scalar application, typed rational boost matrix, sum factoring, casts without determinant-map expansion, redundant congruence tactic, and finite sum commutation.

Parity-normalized columns satisfy E_j >= 2 R_j+549 and R_j = 1 mod 4, where R_j is their sum. If all E_j <= 582 then R_j <= 16 and hence R_j <= 13, so S <= 299. Otherwise E_j >= 583 implies off-diagonal squared sum >=54 and residual trace <=266432. With unchanged boost 92I+J the low branch lattice ceiling is 1020624619; the high branch ceiling is 1035123970. Thus proposed unrestricted bound is 4341624607866880 (normalized 1035123970). This improves the project's R12 target but not the published bounds.

Second track: fuel-recursive ascending partition enumeration, general completeness lemma, and explicit floor-root certificate for all 1255 sorted positive partitions of 23. For each partition, check either the scalar block formula is below the record, strictly between consecutive normalized determinant lattice squares, or the partition is one of the sixteen known candidates. The exact list of sixteen matches the earlier matrix exclusion certificates. This is a scalar classification; to obtain a universal pure-template matrix theorem still requires proving the determinant formula for arbitrary block labels and transporting arbitrary partitions to canonical matrices. Non-template Gram matrices remain unresolved.

No Lean binary available in the delivery container; new proofs are candidates pending host verification. The prior R09 fully audited interval is unchanged; R12 compiled (not yet full-project audited) exceptional upper 1058960404 normalized.

## R14 — determinant bridge and record-level pruning
R13 host: 75/75 modules, 219/219 audited, zero warnings/errors, 126.91s, 57 unchanged. Certified global D(23) interval [2779447296000000,4341624607866880], normalized [662671875,1035123970].
R14 adds a rectangular incidence factorization G=20(I+UV) over rationals and applies det(I+UV)=det(I+VU) twice to obtain the exact pure-template determinant formula. Equal block-size lists give fiber equivalences; the sorted positive block-size theorem combines the R13 square sieve and the sixteen audited exclusions. Sorting arbitrary block labels into ascending order is still a separate formal step. The non-template track adds an equivalence-relation versus induced-path/out-of-alphabet dichotomy and an exact record-level projection pruning theorem: E_j>=1047 gives residual trace <=255760, hence normalized determinant <=660238716 (the Lean theorem uses the weaker record bound 662671875). Every above-record matrix has E_j<=1046 and E_j=7 mod 8, hence E_j<=1039. No new unrestricted global upper bound claimed. All R14 Lean proofs pending host compilation, no Lean executable here.

## R15 — arbitrary class reduction and non-template defects
R14 NonTemplate compiled. Repair the rational sum with explicit ℚ and specify the two rectangular determinant matrices individually. All other R14 mathematical modules are unchanged. The new class theorem uses a quotient of the near relation and sorts the resulting occupied labels by their fiber sizes, then applies the existing sorted-template bound. The normalized above-record dichotomy therefore targets a necessary non-template defect: either an off-alphabet correlation or a nontransitive triple. For an induced path the exact 3×3 principal determinant is n³−19n−18, or 11712 at n=23. For an off-alphabet correlation the scalar three-row determinant is at most 11592. These are local, not unrestricted bounds.

Independent exact single-pair perturbation search: for a pure template G and its inverse K, changing entries ij and ji by δ gives determinant det(G)[(1+δ K_ij)^2−δ² K_ii K_jj]. Exhaust all 1255 partitions, unordered block pairs (within block only when size≥2), and alternative entries −21,−17,…,23. This covers single symmetric pair edits up to within-block permutations; it may count duplicate matrices across templates. 544203 cases, 64566 above record, 365 lattice square-compatible, maximum normalized square-compatible root 703125000. The JSON lists survivors. No realizability or exhaustive non-template claim is made. Test one independent full Bareiss determinant per partition and all arithmetic classifications.

R13 remains the last fully audited interval: 662671875 ≤ D(23)/2^22 ≤ 1035123970. R14 record-level energy pruning compiled; R15 class exclusion and local minor proofs not yet compiled. No Lean executable available locally.

## R16 — edited-template inverse-column obstruction

R15 compiled DefectMinor; TemplateDeterminant failed solely at the final coercion from List Nat to List Rat. The rectangular determinant algebra preceding it elaborated successfully. R16 explicitly proves that the monadic singleton lift of a list is its pointwise cast map before the tuple product and sum rewrites.

The 365 above-record square-compatible single-pair edits from R15 are covered by 72 representatives, identified by the sorted partition, sizes of the edited endpoint blocks, whether they coincide, and the replacement correlation. Permuting equal-sized blocks and permuting rows inside blocks transports these edits. This is not a classification of all non-template Gram matrices.

Split off both edited endpoints as singleton groups. If U is the refined incidence matrix, C the block-constant part, and k the group sizes, the edited Gram is G = 20 I + U C U^T. On block labels define H = 20 I + C diag(k). Since G U = U H, K = D I - U M U^T satisfies G K = 20 D I whenever H M = D C. The integer coefficient matrix M and positive denominator D in each certificate were generated with exact rational arithmetic. The verifier independently checks all 529 entries of the full inverse identity and the actual Bareiss determinant for each representative.

For any sign realization A and each column x, x^T K x = 20 D. Writing s for the group sums, this forces s^T M s = 3 D. Each group sum has its finite parity-restricted domain. The first group is a singleton; setting its sum to +1 loses no information because simultaneous negation of all sums preserves the equation and every second moment. Exhaustive exact enumeration covers 1,682,416 profiles; 2,199 satisfy the inverse equation, and seven matrices have no admissible profile. For each of the 72 representatives, a linear combination of second moments (optionally including the constant feature 1) vanishes modulo 3 on all admissible profiles, but the required aggregate moments of G do not vanish. Therefore none of these 72 matrices is realizable. This result is independently checked by the new dependency-free Python verifier.

The first explicit Lean proof candidate uses partition (1,1,1,5,5,10), editing a singleton-to-five-block correlation from -1 to 3. Its normalized candidate determinant is 667968750, and its refined sizes are (1,1,1,1,4,5,10). The modular separator is (s0+s1)(s2+s3), which vanishes modulo 3 for every admissible profile but sums to -4 for a realizing matrix. General grouped inverse compression and this concrete exclusion are added to the audit. Other 71 representatives and the equivalence reduction remain independently verified Python results, not Lean theorems.

The R13 fully audited global bounds are unchanged. The R14/R15 local defect and energy-pruning modules compiled but the complete audit has not run. No claim of solving order 23, the general problem, or improving published global bounds.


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

## Revision 20 — variance of the Gram spectrum
The clean Linux Codespaces R18 build completed 100/100 modules and all 329 standard-axiom audits; the dashboard dependency override worked. R20 is cumulative from R18 and incorporates R19, whose compilation has not yet been observed. No dependency setup script is replaced.
For any order-23 sign matrix A, the real positive semidefinite Gram G has trace 529, and trace(G^2) >= 23*551 because diagonal entries are 23 and all off-diagonal entries are odd. Its eigenvalues x_i are nonnegative, sum to 529, and satisfy sum (x_i-23)^2 >= 506.
If all x_i <= 40, set y_i=sqrt(x_i/23). Then 0<=y_i<=4/3, sum y_i^2=23, and (x_i-23)^2 <= (529*49/9)*(y_i-1)^2. Consequently sum y_i <= 23-99/1127. AM-GM on y gives det G <= 23^23*(1-99/(23*1127))^46. Exact lattice rounding gives normalized ceiling 997670379. If some x_j >= 40, multiply that eigenvalue by 489/880 before AM-GM; the new sum is at most 23*489/22, so det G <= 40*(489/22)^22. This yields normalized ceiling 986547618. The maximum of the two is 997670379, or 4184532861321216 unnormalized, a proposed unrestricted improvement of 3.6% over R18, not a literature improvement.
The scalar and matrix bridge modules separate the new spectral argument from existing proofs. Exact Python rational inequalities and sample Gram computations are checked independently. No new Lean result is certified until the remote audit passes.


## R21
R20 local build applied the ZIP commit comment correctly; 110 of 112 modules built, including all eight further edited-template exclusions and SignedDirections. VarianceScalar compiled with seven warnings; VarianceGlobal and PaleySeeds failed. R21 removes the unnecessary tactic combinators, uses a simplified real-valued trace identity and explicit diagonal-to-entry conversion, and rewrites the dependent zero-exponent goal before introducing the witness. It retains all 25 compiled edited-template exclusions. R21 adds an independent refined spectral argument with split 391/10, root cap 163/125, mean loss 171875/1907712, and large-eigenvalue weight 213/374. The exact normalized ceilings are 995418444 and 995315618. The unrestricted refined target is 995418444 (unnormalized 4175087561342976); neither R20 nor R21 global bound is yet Lean-certified. The mixed tensor construction adds exact maximality at orders 240*2^k, pending compilation. No dependency files are replaced. Apply directly over R20.

## R22: parity-sensitive spectral variance (pending Lean compilation)
R21 passed on the user's local host: 115 modules, 383 standard-axiom declarations, no warnings, 195.56 s; certified global normalized upper 995418444. For parity-normalized G, g_ij = 3 mod 4 implies g_ij^2 >= 2g_ij+3; diagonal correction is 480. Thus tr(G^2) >= 2S+12627, and spectral variance >= 2S+460. Since S = 7 mod 8, split at S <= 215 or S >= 223. Low branch T=39I+J, det T=62*39^22, trace(TGT^T)=39^2*529+101S; normalized upper 930863827. High branch variance >=906; split at eigenvalue 447/10, square-root cap 279/200, loss 18120000/121374289, attenuation 4843/9834. Exact normalized ceilings 937913818 and 937785530. Combined unrestricted target 937913818 (3933895678492672 unnormalized), not yet kernel certified. Five new matrix exclusions: representatives 16,21,28,30,37. 30/72 implemented, 25/72 audited, all 72 independently excluded in Python. 5,270,975 independent exact checks (99,936 added), 15 simulated build-flow checks. No dependency changes.

## R23: cumulative delivery over R21 and record-level Frobenius cap
The latest supplied local log repeated R21 (115 unchanged modules, 383 audited declarations, PASS, 142.36 s), with no R22 patch application. R23 includes all R22 changed files, and can be applied over either R21 or R22. R21's certified normalized unrestricted ceiling remains 995418444. R22's proposed 937913818 awaits compilation. R23 adds independent scalar and matrix proofs using variance >=3898, split at eigenvalue 69, square-root cap 1733/1000, mean loss 1949000000/3951253881, attenuation weight 10/33. Exact normalized ceilings 661696954 and 661380369 are both below the record 662671875. Thus squared Gram sum >=16065 excludes an above-record determinant; the sum is 1 modulo 8, giving global cap 16057 and off-diagonal squared sum <=3890. This is a necessary restriction, not an unconditional improvement of R22. New Paley witness of order 28 over GF(27), using ternary coefficients modulo X^3-X-1, and exact maximality family 28*2^k. All new R22/R23 declarations pending Lean compilation; shared dependency setup unchanged.

R23 delivery checks: 5,272,817 cumulative independent exact checks (1,842 additional beyond R22), 15 simulated build-flow checks. Lean is not installed in the delivery environment; no new kernel certificate is claimed.

## R24: fourth-root AM-GM variance bound

R23 was fully compiled and audited (126 modules, 424 declarations). The certified normalized bounds are 662671875 <= D(23)/2^22 <= 937913818. This revision keeps every previously certified mathematical module unchanged.

For parity-normalized G, let S be the sum of entries. If S <= 191, apply T=33I+J: det(T)=56*33^22 and tr(TGT^T)=33^2*529+89*S. Exact AM-GM and lattice rounding give normalized ceiling 896970136. Otherwise S >= 199 by S=7 mod 8; the parity Frobenius floor yields spectral variance >=858. Split at x=241/5. For all eigenvalues below that threshold, y=(x/23)^(1/4) lies in [0,c] with c=301/250. K=7116381998539801/1674222656250000. The polynomial identity K(y^4-4y+3)-(y^4-1)^2=(y-1)^2(c-y)P(y) has strictly positive coefficients in P, explicitly listed in VarianceFourthScalar.lean. Thus sum y <= 23 - 27624673828125000/289582005940581133. AM-GM on fourth roots gives det(G) <= 23^23*(1-27624673828125000/(23*289582005940581133))^92. Its normalized floor is 899868107. If an eigenvalue is >=241/5, attenuation by 1202/2651 gives the ceiling floor 899131420. The three cases cover all sign matrices after determinant-preserving parity normalization, targeting unrestricted upper 3774320400662528. This is a project-bound refinement, not a new best published bound.

New concrete edited-template exclusions 24, 31, 32 cover normalized determinants 666562500, 666093750, 689062500 respectively. All inverse entries and full finite profile domains were independently checked; all three Lean implementations remain pending. R24 has 132 sources and 447 audit declarations; 5,340,302 exact checks and 15 simulated build-flow checks passed. Lean unavailable in the delivery environment.


## R25 — Eighth-root variance and tensor closure
R24 host audit passed 132/132 modules and 447 declarations. R25 proposes normalized global upper 884447039 via parity normalization, low total S<=183 using 32I+J, and high total S>=191 using eighth-root variance >=842. The exact polynomial certificates and rational AM-GM ceilings are in data/r25_spectral.json. For any above-record matrix, Frobenius >=14721 implies a determinant below the record; modulo eight gives F<=14713 and off-diagonal budget <=2546. In parity normalization S<=1039 follows from F>=2S+12627 and S=7 mod 8. General tensor powers of the certified Paley seeds give exact maxima at orders 12^a*20^b*28^c*2^k. New Lean statements await kernel verification; all R24 mathematical modules remain unchanged.

## R26: weighted projection and coupled structural budgets

R25 host log: 138/138 modules, 469/469 standard-axiom audit, 230.66 s incremental wall time; 130 unchanged artifacts, no warnings/errors. Confirmed normalized global bounds [662671875,884447039].

For any sign matrix A, use the already certified scaled projection P_i=23 A_i-c_i A_0 with c_0=0 and c_i=G_i0 otherwise. Set B_i=w_i P_i, w_1=23 and w_i=13 for other indices. The determinant is (23^24*13^22)det(A), and squared row norms are w_i^2(12167-23*c_i^2). If c_1^2>=361, the trace is bounded by 13^2*22*12167+23^2*(12167-23*361)=47280962. Integer trace AM-GM gives det(A)^2 <= 47280962^23/[23^23*(23^24*13^22)^2]. Exact determinant-lattice rounding gives 613960831 normalized, below the witness. Pair relocation gives the same bound for any distinct rows. Odd correlation parity then implies |G_ij|<=17 for any above-record candidate. This is a conditional bound, not an unrestricted improvement.

Parity-normalized exceptional entries: if g=3 mod 4 and g is neither -1 nor 3, then (g+5)(g-7)>=0, so g^2>=2g+35. Other entries satisfy g^2>=2g+3, with diagonal adjustment 480. Summing gives F>=2S+12627+32E, where E counts ordered exceptional off-diagonal entries. Combining with R25 F<=14713 and S>=87 yields 2S+32E<=2086 and E<=59. Symmetry makes E even, giving at most 29 unordered pairs (not separately formalized in R26). The coupled inequality is useful for search pruning as S increases.

R26 also implements two more representative matrix exclusions (40,41) with scaled inverse and full-profile modular obstruction, raising implemented coverage to 35/72. Their independent check compares 49152 profiles, confirms the exact candidate determinant and inverse identities. Cumulative Python exact checks 5393992, 15 build-flow checks; Lean verification pending for 19 new audited declarations in four modules. Existing mathematical source hashes preserved; only the audit import/print file changes among old Lean files.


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
