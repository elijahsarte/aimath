module

public import OverfullConjecture.BatchTwo

@[expose] public section

namespace OverfullConjecture

/-! R31: third batch consolidation. External matching decomposition and adjacency
lemmas are explicit hypotheses, never axioms or admitted declarations. -/

/-- R24: the arithmetic of disjoint supports. -/
theorem disjoint_density_capacity (k a b x y : ℕ)
    (hx : x ≤ k * (a / 2)) (hy : y ≤ k * (b / 2)) :
    x + y ≤ k * ((a + b) / 2) := by
  have h : a / 2 + b / 2 ≤ (a + b) / 2 := by omega
  have hm := Nat.mul_le_mul_left k h
  rw [Nat.mul_add] at hm
  omega

/-- R24: one shared vertex; both-even case uses the degree budget at that vertex.
The bounds on the two vertex-deleted parts are explicit graph-count premises. -/
theorem cutvertex_density_capacity (k a b x y x0 y0 d : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : x ≤ k * (a / 2)) (hy : y ≤ k * (b / 2))
    (hx0 : x0 ≤ k * ((a - 1) / 2)) (hy0 : y0 ≤ k * ((b - 1) / 2))
    (hd : d ≤ k) (he : x + y = x0 + y0 + d) :
    x + y ≤ k * ((a + b - 1) / 2) := by
  by_cases h : a / 2 + b / 2 ≤ (a + b - 1) / 2
  · have hm := Nat.mul_le_mul_left k h
    rw [Nat.mul_add] at hm
    omega
  · have hh : (a - 1) / 2 + (b - 1) / 2 + 1 ≤ (a + b - 1) / 2 := by omega
    have hm := Nat.mul_le_mul_left k hh
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm
    omega

/-- R25: capacity slack in a matching, expressed without signed subtraction. -/
theorem matching_slack_iff (l h m r t X : ℕ)
    (hm : m + t = (l + 1) * h) (hr : r + X = h) :
    m ≤ l * h + r ↔ X ≤ t := by
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-- A graph-level reformulation of the retained-slack condition for all sets.
The matching capacity is explicit; no odd-only reduction is assumed here. -/
theorem matching_slack_density_iff {n l : ℕ} (G : Graph n) (M : Finset (Edge n))
    (hno : ¬ HasOverfull G (l + 1))
    (hcap : ∀ S : Finset (Fin n), (inside G S ∩ M).card ≤ S.card / 2) :
    (¬ HasOverfull (removeEdges G M) l) ↔
    ∀ S : Finset (Fin n), S.card / 2 - (inside G S ∩ M).card ≤
      (l + 1) * (S.card / 2) - (inside G S).card := by
  rw [removal_no_overfull_iff]
  constructor <;> intro h S
  · have hb : (inside G S).card ≤ (l + 1) * (S.card / 2) := by
      by_contra hn
      exact hno ⟨S, Nat.lt_of_not_ge hn⟩
    have hc := hcap S
    have hs := h S
    rw [Nat.add_mul, Nat.one_mul] at hb ⊢
    omega
  · have hb : (inside G S).card ≤ (l + 1) * (S.card / 2) := by
      by_contra hn
      exact hno ⟨S, Nat.lt_of_not_ge hn⟩
    have hc := hcap S
    have hs := h S
    rw [Nat.add_mul, Nat.one_mul] at hb hs
    omega

/-- R25: a one-vertex toggle changes doubled matching deficiency by at most one.
The internal matching count either stays unchanged or increases by one. -/
theorem matching_toggle_lipschitz (a m m' : ℤ)
    (hm : m ≤ m') (hm' : m' ≤ m + 1) :
    -1 ≤ (a + 1 - 2 * m') - (a - 2 * m) ∧
    (a + 1 - 2 * m') - (a - 2 * m) ≤ 1 := by omega

/-- R25: if two odd-set deficits obey the Lipschitz bound, domination is sound. -/
theorem matching_constraint_dominance (X Y t u d : ℕ)
    (hXY : X ≤ Y + d) (hdom : u + d ≤ t) (hy : Y ≤ u) : X ≤ t := by omega

/-- Finite exact weighted-average witness. Integer weights encode rational
convex coefficients with a common denominator; zero weights are allowed. -/
theorem weighted_average_witness {r : ℕ} (w p : Fin r → ℕ) (B : ℕ)
    (h : (∑ i, w i * p i) < (∑ i, w i) * B) :
    ∃ i, 0 < w i ∧ p i < B := by
  classical
  by_contra hn
  have hl : ∀ i : Fin r, w i * B ≤ w i * p i := by
    intro i
    by_cases hw : w i = 0
    · simp only [hw, Nat.zero_mul]
      exact Nat.le_refl 0
    · have hp : B ≤ p i := by
        by_contra hbad
        exact hn ⟨i, Nat.pos_of_ne_zero hw, Nat.lt_of_not_ge hbad⟩
      exact Nat.mul_le_mul_left _ hp
  have hs : (∑ i, w i * B) ≤ ∑ i, w i * p i :=
    Finset.sum_le_sum (fun i _ => hl i)
  rw [← Finset.sum_mul] at hs
  omega

/-- R25/R28/R30: a bad matching lower bound plus a finite decomposition with
strictly smaller mean guarantees a good matching in its positive support. -/
theorem weighted_matching_good {n r : ℕ} (M : Fin r → Finset (Edge n))
    (w p : Fin r → ℕ) (B : ℕ) (Good : Finset (Edge n) → Prop)
    (hbad : ∀ i, 0 < w i → ¬ Good (M i) → B ≤ p i)
    (hmean : (∑ i, w i * p i) < (∑ i, w i) * B) :
    ∃ i, 0 < w i ∧ Good (M i) := by
  obtain ⟨i, hw, hp⟩ := weighted_average_witness w p B hmean
  refine ⟨i, hw, ?_⟩
  by_contra hn
  exact (Nat.not_lt.mpr (hbad i hw hn)) hp

/-- The combined penalty principle gives an actual coloring of the original
 graph once the decomposition and bad-penalty lower bound are available. -/
theorem weighted_matching_coloring {n r l : ℕ} (G : Graph n)
    (M : Fin r → Finset (Edge n)) (w p : Fin r → ℕ) (B : ℕ)
    (hm : ∀ i, 0 < w i → EdgeMatching (M i))
    (hbad : ∀ i, 0 < w i → ¬ Colorable (removeEdges G (M i)) l → B ≤ p i)
    (hmean : (∑ i, w i * p i) < (∑ i, w i) * B) : Colorable G (l + 1) := by
  obtain ⟨i, hw, hc⟩ := weighted_matching_good M w p B
    (fun A => Colorable (removeEdges G A) l) hbad hmean
  exact matching_color_extension G (M i) (hm i hw) hc

/-- R26: x_e=1/k, extraction lambda=a/b. The residual row is checked
 using integer numerators; both sides have common denominator bk-ak. -/
theorem fractional_extraction_row (k a b h m r : ℤ)
    (hrow : a * k * (h - r) ≤ b * (k * h - m)) :
    b * m - a * k * r ≤ (b * k - a * k) * h := by
  have he : (b * k - a * k) * h - (b * m - a * k * r) =
      b * (k * h - m) - a * k * (h - r) := by ring
  omega

/-- R26: if the original average is at threshold and a positive-weight
 extracted point has strictly greater penalty, the remaining mean is lower.
 All penalties and weights are scaled integers. -/
theorem fractional_extraction_strict (W a B p q : ℤ)
    (ha : 0 < a) (hp : B < p)
    (he : W * B = a * p + q) : q < (W - a) * B := by
  have hmul : a * B < a * p := Int.mul_lt_mul_of_pos_left hp ha
  have hi : (W - a) * B = W * B - a * B := by ring
  omega

/-- Equality rigidity: an at-threshold mean cannot have positive-weight
 high-penalty points when every remaining point is at least the threshold. -/
theorem weighted_equality_rigidity {r : ℕ} (w p : Fin r → ℕ) (B : ℕ)
    (hmin : ∀ i, 0 < w i → B ≤ p i)
    (he : (∑ i, w i * p i) = (∑ i, w i) * B) :
    ∀ i, 0 < w i → p i = B := by
  classical
  intro j hj
  have hb := hmin j hj
  by_contra hn
  have hlt : B < p j := by omega
  have hstrict : w j * B < w j * p j := mul_lt_mul_of_pos_left hlt hj
  have hall : ∀ i : Fin r, w i * B ≤ w i * p i := by
    intro i
    by_cases hw : w i = 0
    · simp only [hw, Nat.zero_mul]
      exact Nat.le_refl 0
    · exact Nat.mul_le_mul_left _ (hmin i (Nat.pos_of_ne_zero hw))
  have hs : (∑ i, w i * B) < ∑ i, w i * p i := by
    apply Finset.sum_lt_sum
    · intro i _
      exact hall i
    · exact ⟨j, Finset.mem_univ j, hstrict⟩
  rw [← Finset.sum_mul] at hs
  omega

/-- R27: a genuinely inclusion-minimal overfull set exists whenever any
 overfull witness exists. -/
theorem minimal_overfull_exists {n k : ℕ} (G : Graph n) (h : HasOverfull G k) :
    ∃ S : Finset (Fin n), OverfullAt G k S ∧
      ∀ T : Finset (Fin n), T ⊂ S → ¬ OverfullAt G k T := by
  classical
  let P : ℕ → Prop := fun a => ∃ S : Finset (Fin n), OverfullAt G k S ∧ S.card = a
  obtain ⟨U, hU⟩ := h
  have hex : ∃ a, P a := ⟨U.card, U, hU, rfl⟩
  obtain ⟨S, hS, hc⟩ := Nat.find_spec hex
  refine ⟨S, hS, ?_⟩
  intro T hT ho
  have ht : P T.card := ⟨T, ho, rfl⟩
  have hmin := Nat.find_min' hex ht
  have hlt := Finset.card_lt_card hT
  omega

/-- R27: deletion of two vertices from a minimal overfull set forces the
 lost-edge lower bound, with the two-vertex cardinality stated explicitly. -/
theorem minimal_overfull_loss {n k : ℕ} (G : Graph n)
    (S T : Finset (Fin n)) (hT : T ⊂ S) (hcard : T.card + 2 = S.card)
    (hs : OverfullAt G k S)
    (hmin : ∀ U : Finset (Fin n), U ⊂ S → ¬ OverfullAt G k U) :
    k + ((inside G S).card - k * (S.card / 2)) ≤ (inside G S \ inside G T).card := by
  have hsub : inside G T ⊆ inside G S := by
    intro e he
    have hm := Finset.mem_filter.mp he
    have hST := (Finset.ssubset_def.mp hT).1
    exact Finset.mem_filter.mpr ⟨hm.1, hST hm.2.1, hST hm.2.2⟩
  have hlost := Finset.card_sdiff_add_card_eq_card hsub
  have hb : (inside G T).card ≤ k * (T.card / 2) := by
    by_contra hn
    exact hmin T hT (Nat.lt_of_not_ge hn)
  have hh : S.card / 2 = T.card / 2 + 1 := by omega
  rw [hh, Nat.mul_add, Nat.mul_one]
  unfold OverfullAt at hs
  rw [hh, Nat.mul_add, Nat.mul_one] at hs
  omega

/-- R27: odd intersection excess adds; the union/intersection density identity
 and the non-overfull intersection bound are explicit premises. -/
theorem residual_odd_overlap (k a b u i cross : ℤ)
    (_ha : a < k) (_hb : b < k) (hi : k ≤ i)
    (he : a + b = u + i + 2 * cross) (hx : 0 ≤ cross) :
    k - u ≥ (k - a) + (k - b) := by omega

/-- R27: the even-intersection uncrossing inequality contradicts minimality
 when both odd differences obey the degree-cut lower bound. -/
theorem residual_even_overlap_impossible (k a b p q extra : ℤ)
    (ha : a < k) (hb : b < k) (hp : k ≤ p) (hq : k ≤ q)
    (he : a + b = p + q + 2 * extra) (hx : 0 ≤ extra) : False := by omega

/-- R28: one violation forces a lower bound on every other deficit. -/
theorem joint_row_lower_bound (X Y t d : ℕ)
    (hbad : t < X) (hlip : X ≤ Y + d) : t + 1 - d ≤ Y := by omega

/-- R28: scale all rational row contributions by nonnegative integer weights;
 summation preserves the analytic joint lower bound. -/
theorem joint_penalty_lower_bound {r : ℕ} (X t d w : Fin r → ℕ)
    (s : Fin r) (hbad : t s < X s) (hlip : ∀ i, X s ≤ X i + d i) :
    (∑ i, w i * (t s + 1 - d i)) ≤ ∑ i, w i * X i := by
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _
    (joint_row_lower_bound (X s) (X i) (t s) (d i) hbad (hlip i)))

/-- R29: the odd/even strip arithmetic for non-overfull subcubic critical
 supports. Degree-two neighbor disjointness and endpoint deficiency are premises. -/
theorem subcubic_strip_profile (s D : ℕ) (hs : s ≤ 11)
    (hdis : 3 * D ≤ s) (hodd : s % 2 = 1 → 3 ≤ D)
    (heven : s % 2 = 0 → 4 ≤ D) :
    (s = 9 ∨ s = 11) ∧ D = 3 := by
  by_cases h : s % 2 = 0
  · have hd := heven h
    omega
  · have ho : s % 2 = 1 := by omega
    have hd := hodd ho
    omega

/-- R30: a degree-sensitive adjacency inequality transports to a supergraph. -/
theorem adjacency_budget_mono (k d d' c c' : ℕ)
    (hd : d ≤ d') (hc : c ≤ c') (h : k - d + 1 ≤ c) :
    k - d' + 1 ≤ c' := by omega

/-- Pointwise monotonicity of the actual graph degree, not only its maximum. -/
theorem degree_subgraph_mono {n : ℕ} {G H : Graph n} (h : H.edges ⊆ G.edges)
    (v : Fin n) : degree H v ≤ degree G v := by
  unfold degree
  apply Finset.card_le_card
  intro e he
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h hm, hp⟩

/-- Degree is at most maximum degree. -/
theorem degree_le_delta_bound {n : ℕ} (G : Graph n) (v : Fin n) : degree G v ≤ delta G := by
  unfold delta
  exact Finset.le_sup (f := degree G) (Finset.mem_univ v)

/-- Full degree forces every available incident edge into the subgraph. -/
theorem saturated_star_forced {n k : ℕ} {G H : Graph n}
    (hsub : H.edges ⊆ G.edges) (hd : delta G ≤ k) (v : Fin n)
    (hv : degree H v = k) (e : Edge n) (he : e ∈ G.edges)
    (hi : e.1 = v ∨ e.2 = v) : e ∈ H.edges := by
  classical
  let A := H.edges.filter (fun f => f.1 = v ∨ f.2 = v)
  let B := G.edges.filter (fun f => f.1 = v ∨ f.2 = v)
  have hs : A ⊆ B := by
    intro f hf
    have h := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hsub h.1, h.2⟩
  have ha : A.card = k := hv
  have hb : B.card ≤ k := le_trans (degree_le_delta_bound G v) hd
  have heq : A = B := by
    by_contra hn
    have hstrict : A ⊂ B := Finset.ssubset_def.mpr ⟨hs, fun hr => hn (Finset.Subset.antisymm hs hr)⟩
    have hlt := Finset.card_lt_card hstrict
    omega
  have hem : e ∈ B := Finset.mem_filter.mpr ⟨he, hi⟩
  rw [← heq] at hem
  exact (Finset.mem_filter.mp hem).1

/-- The maximum-degree neighbors other than the excluded terminal. -/
noncomputable def majorNeighbors {n : ℕ} (G : Graph n) (k : ℕ) (x y : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun z => z ≠ y ∧ degree G z = k ∧
    ((x,z) ∈ G.edges ∨ (z,x) ∈ G.edges))

/-- R30: major neighbors survive passage to a degree-capped supergraph. -/
theorem majorNeighbors_mono {n k : ℕ} {G H : Graph n}
    (hsub : H.edges ⊆ G.edges) (hd : delta G ≤ k) (x y : Fin n) :
    majorNeighbors H k x y ⊆ majorNeighbors G k x y := by
  classical
  intro z hz
  unfold majorNeighbors at hz ⊢
  obtain ⟨_, hne, hdeg, hadj⟩ := Finset.mem_filter.mp hz
  have hle := degree_subgraph_mono hsub z
  have hup := le_trans (degree_le_delta_bound G z) hd
  have heq : degree G z = k := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne, heq, ?_⟩
  rcases hadj with h | h
  · exact Or.inl (hsub h)
  · exact Or.inr (hsub h)

/-- Explicit external Vizing adjacency lemma interface (both orientations).
It is a proposition, not an axiom. -/
def AdjacencyPremise : Prop := ∀ (n k : ℕ) (H : Graph n),
  delta H = k → CriticalAt H k → ∀ e ∈ H.edges,
    k - degree H e.2 + 1 ≤ (majorNeighbors H k e.1 e.2).card ∧
    k - degree H e.1 + 1 ≤ (majorNeighbors H k e.2 e.1).card

/-- Retain only edges satisfying the two degree-sensitive inequalities. -/
noncomputable def adjacencyPrune {n : ℕ} (G : Graph n) (k : ℕ) : Graph n := by
  classical
  let E := G.edges.filter (fun e =>
    k - degree G e.2 + 1 ≤ (majorNeighbors G k e.1 e.2).card ∧
    k - degree G e.1 + 1 ≤ (majorNeighbors G k e.2 e.1).card)
  exact ⟨E, fun e he => G.ordered e (Finset.mem_filter.mp he).1⟩

theorem adjacencyPrune_subset {n : ℕ} (G : Graph n) (k : ℕ) :
    (adjacencyPrune G k).edges ⊆ G.edges := by
  classical
  intro e he
  unfold adjacencyPrune at he
  exact (Finset.mem_filter.mp he).1

/-- R30: actual graph-level preservation of every critical core by pruning. -/
theorem adjacencyPrune_preserves {n k : ℕ} {G H : Graph n}
    (hv : VizingUpper) (ha : AdjacencyPremise) (hd : delta G ≤ k)
    (hsub : H.edges ⊆ G.edges) (hc : CriticalAt H k) :
    H.edges ⊆ (adjacencyPrune G k).edges := by
  classical
  have hk := critical_core_delta hv (le_trans (delta_mono hsub) hd) hc
  intro e he
  have h := ha n k H hk hc e he
  have hd1 := degree_subgraph_mono hsub e.1
  have hd2 := degree_subgraph_mono hsub e.2
  have hm1 := Finset.card_le_card (majorNeighbors_mono hsub hd e.1 e.2)
  have hm2 := Finset.card_le_card (majorNeighbors_mono hsub hd e.2 e.1)
  unfold adjacencyPrune
  exact Finset.mem_filter.mpr ⟨hsub he,
    adjacency_budget_mono k _ _ _ _ hd2 hm1 h.1,
    adjacency_budget_mono k _ _ _ _ hd1 hm2 h.2⟩

/-- General core-preserving deletion equivalence, independent of the choice of
 pruning algorithm. -/
theorem critical_preserving_coloring {n k : ℕ} (G J : Graph n)
    (hsub : J.edges ⊆ G.edges)
    (hpres : ∀ H : Graph n, H.edges ⊆ G.edges → CriticalAt H k → H.edges ⊆ J.edges) :
    Colorable G k ↔ Colorable J k := by
  constructor
  · exact colorable_mono hsub
  · intro hc
    by_contra hn
    obtain ⟨H, hHG, hH⟩ := critical_core_exists n k G hn
    exact hH.1 (colorable_mono (hpres H hHG hH) hc)

/-- R30: graph-level degree-sensitive pruning equivalence, conditional only on
 the two explicit classical graph-theoretic premises. -/
theorem adjacencyPrune_colorable {n k : ℕ} (G : Graph n)
    (hv : VizingUpper) (ha : AdjacencyPremise) (hd : delta G ≤ k) :
    Colorable G k ↔ Colorable (adjacencyPrune G k) k := by
  exact critical_preserving_coloring G (adjacencyPrune G k) (adjacencyPrune_subset G k)
    (fun _ hsub hc => adjacencyPrune_preserves hv ha hd hsub hc)

/-- R30: repeated pruning retains the exact coloring equivalence. -/
noncomputable def adjacencyIter {n : ℕ} (G : Graph n) (k : ℕ) : ℕ → Graph n
  | 0 => G
  | t + 1 => adjacencyPrune (adjacencyIter G k t) k

theorem adjacencyIter_delta {n k : ℕ} (G : Graph n) (t : ℕ) :
    delta (adjacencyIter G k t) ≤ delta G := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact le_trans (delta_mono (adjacencyPrune_subset (adjacencyIter G k t) k)) ih

theorem adjacencyIter_colorable {n k : ℕ} (G : Graph n) (t : ℕ)
    (hv : VizingUpper) (ha : AdjacencyPremise) (hd : delta G ≤ k) :
    Colorable G k ↔ Colorable (adjacencyIter G k t) k := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    exact ih.trans (adjacencyPrune_colorable (adjacencyIter G k t) hv ha
      (le_trans (adjacencyIter_delta G t) hd))

/-- An empty pruned graph certifies the original coloring, with no appeal to
 an induction threshold for the residual graph. -/
theorem adjacencyIter_empty_colorable {n k : ℕ} (G : Graph n) (t : ℕ)
    (hv : VizingUpper) (ha : AdjacencyPremise) (hd : delta G ≤ k)
    (he : (adjacencyIter G k t).edges.card = 0) : Colorable G k := by
  apply (adjacencyIter_colorable G t hv ha hd).mpr
  apply colorable_of_edge_count
  omega

/-- R30: any forced proper overfull edge subset contradicts criticality. -/
theorem forced_overfull_reject {n k : ℕ} {H F : Graph n}
    (hc : CriticalAt H k) (hs : F.edges ⊂ H.edges) (ho : HasOverfull F k) : False :=
  coloring_no_overfull F (hc.2 F hs) ho

/-- R30: a critical core is either hit by the matching or remains a subgraph
 of the residual. This is the exact combinatorial meaning of core avoidance. -/
theorem core_survives_removal_iff {n : ℕ} (G Q : Graph n) (M : Finset (Edge n))
    (hs : Q.edges ⊆ G.edges) :
    Q.edges ⊆ (removeEdges G M).edges ↔ ∀ e ∈ Q.edges, e ∉ M := by
  constructor
  · intro h e he
    exact (Finset.mem_sdiff.mp (h he)).2
  · intro h e he
    exact Finset.mem_sdiff.mpr ⟨hs he, h e he⟩

/-- R30: complete core coverage is an explicit hypothesis; avoiding each listed
 core implies residual colorability and therefore gives the extra-color extension. -/
theorem core_avoiding_matching {n l : ℕ} (G : Graph n) (M : Finset (Edge n))
    (hm : EdgeMatching M) (Q : List (Graph n))
    (hcover : ∀ H : Graph n, H.edges ⊆ (removeEdges G M).edges → CriticalAt H l →
      ∃ C ∈ Q, C.edges ⊆ H.edges)
    (hhit : ∀ C ∈ Q, ∃ e ∈ C.edges, e ∈ M) : Colorable G (l + 1) := by
  apply matching_color_extension G M hm
  by_contra hn
  obtain ⟨H, hH, hc⟩ := critical_core_exists n l (removeEdges G M) hn
  obtain ⟨C, hC, hsub⟩ := hcover H hH hc
  obtain ⟨e, he, hmem⟩ := hhit C hC
  exact (Finset.mem_sdiff.mp (hH (hsub he))).2 hmem

/-- An actual matching obeys every induced-set capacity bound, via the
already certified coloring soundness theorem at palette one. -/
theorem matching_inside_capacity {n : ℕ} (G : Graph n) (M : Finset (Edge n))
    (hm : EdgeMatching M) (S : Finset (Fin n)) : (inside G S ∩ M).card ≤ S.card / 2 := by
  classical
  let H : Graph n := ⟨G.edges ∩ M, fun e he => G.ordered e (Finset.mem_inter.mp he).1⟩
  have hc : Colorable H 1 := by
    refine ⟨fun _ => ⟨0, by decide⟩, ?_⟩
    intro e f hne ht _
    exact hm e.val (Finset.mem_inter.mp e.property).2 f.val
      (Finset.mem_inter.mp f.property).2 (fun h => hne (Subtype.ext h)) ht
  have hno := coloring_no_overfull H hc
  have hi : inside H S = inside G S ∩ M := by
    ext e
    simp only [inside, H, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hb : (inside H S).card ≤ 1 * (S.card / 2) := by
    by_contra hn
    exact hno ⟨S, Nat.lt_of_not_ge hn⟩
  rw [hi, Nat.one_mul] at hb
  exact hb

/-- R25: exact graph-level slack equivalence for actual matchings, with no
additional capacity hypothesis. -/
theorem actual_matching_slack_iff {n l : ℕ} (G : Graph n) (M : Finset (Edge n))
    (hm : EdgeMatching M) (hno : ¬ HasOverfull G (l + 1)) :
    (¬ HasOverfull (removeEdges G M) l) ↔
    ∀ S : Finset (Fin n), S.card / 2 - (inside G S ∩ M).card ≤
      (l + 1) * (S.card / 2) - (inside G S).card :=
  matching_slack_density_iff G M hno (matching_inside_capacity G M hm)

/-- R28: weighted joint bound gives a good matching whenever a finite
ensemble has the required mean and every bad member violates a retained row.
The row-coverage and fractional decomposition are explicit inputs. -/
theorem joint_weighted_matching_good {n r q : ℕ}
    (M : Fin r → Finset (Edge n)) (w : Fin r → ℕ) (X : Fin r → Fin q → ℕ)
    (t c : Fin q → ℕ) (d : Fin q → Fin q → ℕ) (B : ℕ)
    (Good : Finset (Edge n) → Prop)
    (hrow : ∀ j, 0 < w j → ¬ Good (M j) → ∃ s, t s < X j s)
    (hlip : ∀ j s i, X j s ≤ X j i + d s i)
    (hthreshold : ∀ s, B ≤ ∑ i, c i * (t s + 1 - d s i))
    (hmean : (∑ j, w j * (∑ i, c i * X j i)) < (∑ j, w j) * B) :
    ∃ j, 0 < w j ∧ Good (M j) := by
  refine weighted_matching_good M w (fun j => ∑ i, c i * X j i) B Good ?_ hmean
  intro j hw hbad
  obtain ⟨s, hs⟩ := hrow j hw hbad
  exact le_trans (hthreshold s) (joint_penalty_lower_bound (X j) t (d s) c s hs (hlip j s))

/-- R25: a uniform internal-edge marginal gives the exact mean deficit.
Here h is the matching capacity, m the internal edge count, and t its slack.
The row marginal is explicit; it must be justified by the decomposition. -/
theorem weighted_deficit_mean {r : ℕ} (k h m t : ℕ) (w a X : Fin r → ℕ)
    (hslack : m + t = k * h) (hdef : ∀ i, a i + X i = h)
    (hmarginal : k * (∑ i, w i * a i) = (∑ i, w i) * m) :
    k * (∑ i, w i * X i) = (∑ i, w i) * t := by
  have hsum : (∑ i, w i * a i) + (∑ i, w i * X i) = (∑ i, w i) * h := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Nat.mul_add, hdef i]
  have htotal := congrArg (fun z : ℕ => k * z) hsum
  rw [Nat.mul_add, hmarginal] at htotal
  have hright : k * ((∑ i, w i) * h) = (∑ i, w i) * m + (∑ i, w i) * t := by
    calc
      k * ((∑ i, w i) * h) = (∑ i, w i) * (k * h) := by ring
      _ = (∑ i, w i) * (m + t) := by rw [hslack]
      _ = _ := by rw [Nat.mul_add]
  omega

/-- R30: every degree-sensitive pruning sequence reaches a stable edge set.
The proof uses the minimum edge count attained by any iterate. -/
theorem adjacencyIter_stable {n : ℕ} (G : Graph n) (k : ℕ) :
    ∃ t, (adjacencyIter G k (t + 1)).edges = (adjacencyIter G k t).edges := by
  classical
  let P : ℕ → Prop := fun m => ∃ t, (adjacencyIter G k t).edges.card = m
  have hex : ∃ m, P m := ⟨G.edges.card, 0, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  refine ⟨t, ?_⟩
  have hsub : (adjacencyIter G k (t + 1)).edges ⊆ (adjacencyIter G k t).edges :=
    adjacencyPrune_subset (adjacencyIter G k t) k
  by_contra hne
  have hstrict := Finset.ssubset_def.mpr ⟨hsub, fun hr => hne (Finset.Subset.antisymm hsub hr)⟩
  have hlt := Finset.card_lt_card hstrict
  have hp : P (adjacencyIter G k (t + 1)).edges.card := ⟨t + 1, rfl⟩
  have hmin := Nat.find_min' hex hp
  omega

end OverfullConjecture
