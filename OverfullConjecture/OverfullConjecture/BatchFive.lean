module

public import OverfullConjecture.BatchFour

@[expose] public section

namespace OverfullConjecture

/-! R50: fifth-batch consolidation with explicit original-edge subtype projection.
The finite enumerations, Vizing premises,
and integral-flow sufficiency are not axioms. Counting premises are explicit. -/

/-- R41: degree-maximal extensions exist at a fixed palette, without a density premise. -/
theorem degree_maximal_extension {n k : ℕ} (G : Graph n) (hd : delta G ≤ k) :
    ∃ H : Graph n, G.edges ⊆ H.edges ∧ delta H ≤ k ∧
      (∀ J : Graph n, H.edges ⊂ J.edges → k < delta J) := by
  classical
  let N := (Finset.univ : Finset (Edge n)).card
  let P : ℕ → Prop := fun a => ∃ H : Graph n, G.edges ⊆ H.edges ∧
    delta H ≤ k ∧ N - H.edges.card = a
  have hex : ∃ a, P a := ⟨N - G.edges.card, G, fun _ h => h, hd, rfl⟩
  obtain ⟨H, hsub, hk, hcard⟩ := Nat.find_spec hex
  refine ⟨H, hsub, hk, ?_⟩
  intro J hj
  by_contra hn
  have hjsub := (Finset.ssubset_def.mp hj).1
  have hp : P (N - J.edges.card) := ⟨J, fun _ h => hjsub (hsub h), Nat.le_of_not_gt hn, rfl⟩
  have hmin := Nat.find_min' hex hp
  have hlt := Finset.card_lt_card hj
  have hcap : J.edges.card ≤ N := Finset.card_le_card (Finset.subset_univ J.edges)
  omega

/-- R41: exact lower bound on the number of internal edges absent from a non-overfull subgraph. -/
theorem extension_deletion_budget {n k : ℕ} {G H : Graph n}
    (hsub : H.edges ⊆ G.edges) (hno : ¬ HasOverfull H k) (S : Finset (Fin n)) :
    (inside G S).card - k * (S.card / 2) ≤ (inside G S \ inside H S).card := by
  have hcount := Finset.card_sdiff_add_card_eq_card (inside_mono hsub S)
  have hb : (inside H S).card ≤ k * (S.card / 2) := by
    by_contra h
    exact hno ⟨S, Nat.lt_of_not_ge h⟩
  omega

/-- At least one edge of an overfull row is missing in any non-overfull subgraph. -/
theorem overfull_branch_edge {n k : ℕ} {G H : Graph n}
    (hsub : H.edges ⊆ G.edges) (hno : ¬ HasOverfull H k)
    (S : Finset (Fin n)) (ho : OverfullAt G k S) :
    ∃ e ∈ inside G S, e ∉ H.edges := by
  have h := extension_deletion_budget hsub hno S
  unfold OverfullAt at ho
  have hp : 0 < (inside G S \ inside H S).card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hp
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp he
  refine ⟨e, hi, ?_⟩
  intro hh
  exact hn (Finset.mem_filter.mpr ⟨hh, (Finset.mem_filter.mp hi).2⟩)

/-- Every required subgraph survives deletion of an absent edge. -/
theorem extension_survives_branch {n : ℕ} {G H : Graph n} (e : Edge n)
    (hsub : H.edges ⊆ G.edges) (he : e ∉ H.edges) :
    H.edges ⊆ (removeEdges G {e}).edges := by
  intro f hf
  refine Finset.mem_sdiff.mpr ⟨hsub hf, ?_⟩
  intro h
  exact he ((Finset.mem_singleton.mp h) ▸ hf)

/-- R41: a deletion cover is sound. The supplied node predicate encodes a finite
or implicit certificate: every overfull node admits all deletions of a chosen
row outside the base, and every non-overfull node has a verified coloring. -/
theorem deletion_cover_sound {n k : ℕ} (C G H : Graph n)
    (R : Graph n → Prop) (hroot : R G) (hCG : C.edges ⊆ H.edges)
    (hHG : H.edges ⊆ G.edges) (hno : ¬ HasOverfull H k)
    (hleaf : ∀ J : Graph n, R J → ¬ HasOverfull J k → Colorable J k)
    (hbranch : ∀ J : Graph n, R J → HasOverfull J k →
      ∃ S : Finset (Fin n), OverfullAt J k S ∧
        ∀ e ∈ inside J S, e ∉ C.edges → R (removeEdges J {e})) : Colorable H k := by
  classical
  let P : ℕ → Prop := fun a => ∃ J : Graph n, R J ∧ H.edges ⊆ J.edges ∧ J.edges.card = a
  have hex : ∃ a, P a := ⟨G.edges.card, G, hroot, hHG, rfl⟩
  obtain ⟨J, hR, hHJ, hcard⟩ := Nat.find_spec hex
  by_cases ho : HasOverfull J k
  · obtain ⟨S, hS, hchildren⟩ := hbranch J hR ho
    obtain ⟨e, he, hnot⟩ := overfull_branch_edge hHJ hno S hS
    have hc : e ∉ C.edges := fun h => hnot (hCG h)
    have hr := hchildren e he hc
    have hs := extension_survives_branch e hHJ hnot
    have hm : P (removeEdges J {e}).edges.card := ⟨removeEdges J {e}, hr, hs, rfl⟩
    have hmin := Nat.find_min' hex hm
    have hstrict : (removeEdges J {e}).edges ⊂ J.edges := by
      apply Finset.ssubset_def.mpr
      refine ⟨removeEdges_subset J {e}, ?_⟩
      intro hrev
      exact (Finset.mem_sdiff.mp (hrev (Finset.mem_filter.mp he).1)).2 (Finset.mem_singleton.mpr rfl)
    have hlt := Finset.card_lt_card hstrict
    omega
  · exact colorable_mono hHJ (hleaf J hR ho)

/-- R42: odd-cut deficit identity implies the exact residual obstruction criterion. -/
theorem odd_cut_deficiency_iff (l s m D c : ℕ) (hs : s % 2 = 1)
    (hcount : D + c + 2 * m = l * s) :
    l * (s / 2) < m ↔ D + c + 2 ≤ l := by
  have h := congrArg (fun z : ℕ => l * z) (show s = 2 * (s / 2) + 1 by omega)
  have he : l * (2 * (s / 2) + 1) = 2 * (l * (s / 2)) + l := by ring
  rw [he] at h
  omega

/-- No overfull residual can have a cut greater than l-2. -/
theorem residual_cut_budget (l D c : ℕ) (h : D + c + 2 ≤ l) :
    c ≤ l - 2 ∧ D ≤ l - 2 := by omega

/-- R42: the only subcubic odd-overfull deficiency/cut pairs. -/
theorem cubic_overfull_cut_types (s m D c : ℕ) (hs : s % 2 = 1)
    (hcount : D + c + 2 * m = 3 * s) (ho : 3 * (s / 2) < m) :
    (D = 1 ∧ c = 0) ∨ (D = 0 ∧ c = 1) := by
  have h := (odd_cut_deficiency_iff 3 s m D c hs hcount).mp ho
  omega

/-- A simple subcubic odd overfull set has at least five vertices. -/
theorem cubic_witness_order (s m : ℕ) (hs : s % 2 = 1)
    (hcap : 2 * m ≤ s * (s - 1)) (ho : 3 * (s / 2) < m) : 5 ≤ s := by
  by_contra hn
  have h : s = 1 ∨ s = 3 := by omega
  rcases h with h | h <;> subst s <;> omega

/-- R42: two disjoint witnesses of order at least five leave fewer than five
vertices in the quartic conjecture strip, so a third cannot be disjoint. -/
theorem cubic_witness_packing (n a b c : ℕ) (hn : n < 12)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (hc : 5 ≤ c) : ¬ a + b + c ≤ n := by omega

/-- R42: deficiency outside the forced endpoints and additional matched endpoints
must fit the residual overfull budget. -/
theorem local_endpoint_budget (k B extra D : ℕ)
    (hD : D = B + extra) (ho : D + 2 ≤ k - 1) : B + extra ≤ k - 3 := by omega

/-- R43: low-low incidence cap from the major-neighbor budget (VAL). -/
theorem low_neighbor_capacity (k d e h p : ℕ)
    (hpartition : d = h + p) (hval : k - e + 1 ≤ p) (he : e ≤ k) :
    h + k + 1 ≤ d + e := by omega

/-- R43: a low vertex has the advertised minimum number of major incidences. -/
theorem major_demand_lower (d h H p : ℕ) (hp : d = h + p) (hh : h ≤ H) :
    d - H ≤ p := by omega

/-- R43: the degree-four low-low edge must join two degree-three vertices. -/
theorem quartic_low_edge (d e h : ℕ) (hd : d ≤ 3) (he : e ≤ 3)
    (hh : 1 ≤ h) (hval : h + 5 ≤ d + e) : d = 3 ∧ e = 3 ∧ h = 1 := by omega

/-- R44: a degree-two low vertex cannot have a low neighbor at palette five. -/
theorem quintic_two_isolated (e h : ℕ) (he : e ≤ 4) (hval : h + 6 ≤ 2 + e) : h = 0 := by omega

/-- R44: a degree-three low vertex can meet only a degree-four low vertex,
and then each endpoint has exactly one low neighbor. -/
theorem quintic_mixed_edge (e h h' : ℕ) (he : e ≤ 4) (hh : 1 ≤ h) (hh' : 1 ≤ h')
    (hv : h + 6 ≤ 3 + e) (hv' : h' + 6 ≤ e + 3) : e = 4 ∧ h = 1 ∧ h' = 1 := by omega

/-- R44: the remaining degree-four low components have internal maximum degree two. -/
theorem quintic_four_capacity (e h : ℕ) (he : e ≤ 4) (hv : h + 6 ≤ 4 + e) : h ≤ 2 := by omega

/-- R44: simplicity requires every major vertex to have enough low neighbors. -/
theorem major_column_minimum (k c s p : ℕ) (hp : p + s = k) (hs : p + 1 ≤ c) :
    k + 1 - c ≤ s := by omega

/-- R44: an actual degree partition requires the aggregate cross-incidence budget. -/
theorem major_total_capacity {c : ℕ} (s : Fin c → ℕ) (k : ℕ)
    (h : ∀ j, k + 1 - c ≤ s j) : c * (k + 1 - c) ≤ ∑ j, s j := by
  calc
    c * (k + 1 - c) = ∑ _j : Fin c, (k + 1 - c) := by simp
    _ ≤ ∑ j, s j := Finset.sum_le_sum (fun j _ => h j)

/-- R45: nested incidence budget from the exact threshold count identity. -/
theorem nested_incidence_budget {r q : ℕ} (m : Fin r → ℕ) (L N : Fin q → ℕ)
    (capacity T : ℕ) (hm : (∑ i, m i) ≤ T) (hL : ∀ j, L j ≤ N j)
    (hcap : T + (∑ j, N j) ≤ capacity) : (∑ i, m i) + (∑ j, L j) ≤ capacity := by
  have h : (∑ j, L j) ≤ ∑ j, N j := Finset.sum_le_sum (fun j _ => hL j)
  omega

/-- R47: actual low degrees differ from the cross incidences by twice the low edge count. -/
theorem full_incidence_parity (D T e : ℕ) (h : D = T + 2 * e) : D % 2 = T % 2 ∧ T ≤ D := by omega

/-- R46/R47: binary incidence column capacity on an arbitrary selected row set. -/
theorem incidence_column_capacity {r c : ℕ} (x : Fin r → Fin c → ℕ)
    (d : Fin r → ℕ) (s : Fin c → ℕ) (A : Fin r → Bool) (j : Fin c)
    (hbin : ∀ i, x i j ≤ 1) (hallowed : ∀ i, 0 < x i j → s j < d i)
    (hcol : (∑ i, x i j) = s j) :
    (∑ i, if A i then x i j else 0) ≤
      min (s j) (∑ i, if A i = true ∧ s j < d i then 1 else 0) := by
  apply le_min
  · rw [← hcol]
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  · apply Finset.sum_le_sum
    intro i _
    by_cases ha : A i = true
    · by_cases hb : s j < d i
      · simpa [ha, hb] using hbin i
      · have hz : x i j = 0 := by
          by_contra hn
          exact hb (hallowed i (Nat.pos_of_ne_zero hn))
        simp [ha, hb, hz]
    · have hf : A i = false := by cases h : A i <;> simp_all
      simp [hf]

/-- R46/R47: exact sum of the column capacities bounds selected cross incidences. -/
theorem incidence_subset_capacity {r c : ℕ} (x : Fin r → Fin c → ℕ)
    (d : Fin r → ℕ) (s : Fin c → ℕ) (A : Fin r → Bool)
    (hbin : ∀ i j, x i j ≤ 1) (hallowed : ∀ i j, 0 < x i j → s j < d i)
    (hcol : ∀ j, (∑ i, x i j) = s j) :
    (∑ i, if A i then (∑ j, x i j) else 0) ≤
      ∑ j, min (s j) (∑ i, if A i = true ∧ s j < d i then 1 else 0) := by
  have hswap : (∑ i, if A i then (∑ j, x i j) else 0) =
      ∑ i, ∑ j, if A i then x i j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha : A i = true <;> simp [ha]
  rw [hswap, Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => incidence_column_capacity x d s A j
    (fun i => hbin i j) (fun i => hallowed i j) (hcol j))

/-- R46/R47: lower Hall inequalities follow from a concrete binary matrix. -/
theorem incidence_hall_lower {r c : ℕ} (x : Fin r → Fin c → ℕ)
    (d m : Fin r → ℕ) (s : Fin c → ℕ) (A : Fin r → Bool)
    (hbin : ∀ i j, x i j ≤ 1) (hallowed : ∀ i j, 0 < x i j → s j < d i)
    (hcol : ∀ j, (∑ i, x i j) = s j) (hrow : ∀ i, m i ≤ ∑ j, x i j) :
    (∑ i, if A i then m i else 0) ≤
      ∑ j, min (s j) (∑ i, if A i = true ∧ s j < d i then 1 else 0) := by
  apply le_trans _ (incidence_subset_capacity x d s A hbin hallowed hcol)
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : A i = true
  · simpa [ha] using hrow i
  · simp [ha]

/-- R47: upper Hall inequalities in subtraction-free cut form, for a concrete matrix. -/
theorem incidence_hall_upper {r c : ℕ} (x : Fin r → Fin c → ℕ)
    (d : Fin r → ℕ) (s : Fin c → ℕ) (A : Fin r → Bool)
    (hbin : ∀ i j, x i j ≤ 1) (hallowed : ∀ i j, 0 < x i j → s j < d i)
    (hcol : ∀ j, (∑ i, x i j) = s j) (hrow : ∀ i, (∑ j, x i j) ≤ d i) :
    (∑ j, s j) ≤ (∑ i, if A i then 0 else d i) +
      ∑ j, min (s j) (∑ i, if A i = true ∧ s j < d i then 1 else 0) := by
  have hcap := incidence_subset_capacity x d s A hbin hallowed hcol
  have hout : (∑ i, if A i then 0 else (∑ j, x i j)) ≤ ∑ i, if A i then 0 else d i := by
    apply Finset.sum_le_sum
    intro i _
    by_cases ha : A i = true
    · simp [ha]
    · simpa [ha] using hrow i
  have hsum : (∑ i, if A i then 0 else (∑ j, x i j)) +
      (∑ i, if A i then (∑ j, x i j) else 0) = ∑ j, s j := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i, ((if A i then 0 else (∑ j, x i j)) + (if A i then (∑ j, x i j) else 0))) =
          ∑ i, ∑ j, x i j := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases ha : A i = true <;> simp [ha]
      _ = ∑ j, ∑ i, x i j := Finset.sum_comm
      _ = ∑ j, s j := Finset.sum_congr rfl (fun j _ => hcol j)
  omega

/-- R47: the upper cut inequality is equivalent to the complementary deficit form
when the total row capacity is at least the cross total. -/
theorem full_hall_deficit_iff (D A B T C : ℕ) (h : D = A + B) (ht : T ≤ D) :
    T ≤ B + C ↔ A - C ≤ D - T := by omega

/-- R46: every color class has full matching capacity in a tight coloring,
provided the color counts partition the edges. -/
theorem tight_class_capacity {k : ℕ} (a : Fin k → ℕ) (h : ℕ)
    (hc : ∀ i, a i ≤ h) (ht : (∑ i, a i) = k * h) (i : Fin k) : a i = h := by
  by_contra hn
  have hlt : a i < h := lt_of_le_of_ne (hc i) hn
  have hs : (∑ j, a j) < ∑ _j : Fin k, h := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hc j
    · exact ⟨i, Finset.mem_univ i, hlt⟩
  have he : (∑ _j : Fin k, h) = k * h := by simp
  rw [he] at hs
  omega

/-- R46: a matching obtained from a missing color gives a full-size class in a tight graph
as soon as its residual is colorable. This uses the actual graph removal identity. -/
theorem tight_matching_size {n l : ℕ} (G : Graph n) (M : Finset (Edge n))
    (hsub : M ⊆ G.edges) (hm : EdgeMatching M)
    (ht : G.edges.card = (l + 1) * (n / 2))
    (hc : Colorable (removeEdges G M) l) : M.card = n / 2 := by
  have hcap := matching_inside_capacity G M (hm) Finset.univ
  have hi : inside G Finset.univ = G.edges := by ext e; simp [inside]
  have hj : inside (removeEdges G M) Finset.univ = (removeEdges G M).edges := by ext e; simp [inside]
  have he : G.edges ∩ M = M := by
    ext e
    constructor
    · exact fun h => (Finset.mem_inter.mp h).2
    · exact fun h => Finset.mem_inter.mpr ⟨hsub h, h⟩
  rw [hi, he, Finset.card_univ, Fintype.card_fin] at hcap
  have hcount := inside_removal_count G M Finset.univ
  rw [hi, hj, he] at hcount
  have hno := coloring_no_overfull (removeEdges G M) hc
  have hb : (inside (removeEdges G M) Finset.univ).card ≤ l * ((Finset.univ : Finset (Fin n)).card / 2) := by
    by_contra hn
    exact hno ⟨Finset.univ, Nat.lt_of_not_ge hn⟩
  rw [hj, Finset.card_univ, Fintype.card_fin] at hb
  rw [Nat.add_mul, Nat.one_mul] at ht
  omega

/-- Remove the chosen palette index by a strictly increasing reindexing of the other indices. -/
theorem removed_color_index_injective {l : ℕ} (a b i : Fin (l + 1))
    (ha : a ≠ i) (hb : b ≠ i)
    (h : (if a.val < i.val then a.val else a.val - 1) =
      (if b.val < i.val then b.val else b.val - 1)) : a = b := by
  have hane : a.val ≠ i.val := fun h => ha (Fin.ext h)
  have hbne : b.val ≠ i.val := fun h => hb (Fin.ext h)
  apply Fin.ext
  by_cases h1 : a.val < i.val <;> by_cases h2 : b.val < i.val <;> simp [h1, h2] at h <;> omega

/-- R46: deleting one actual color class preserves a proper coloring on the smaller palette. -/
theorem color_class_strip {n l : ℕ} (G : Graph n)
    (c : ↥G.edges → Fin (l + 1))
    (hp : ∀ e f : ↥G.edges, e ≠ f → Touch e.val f.val → c e ≠ c f)
    (i : Fin (l + 1)) :
    ∃ M : Finset (Edge n), M ⊆ G.edges ∧ EdgeMatching M ∧
      (∀ e : ↥G.edges, e.val ∈ M ↔ c e = i) ∧ Colorable (removeEdges G M) l := by
  classical
  let M := G.edges.filter (fun e => ∃ he : e ∈ G.edges, c ⟨e, he⟩ = i)
  have hs : M ⊆ G.edges := fun _ h => (Finset.mem_filter.mp h).1
  have hmem (e : ↥G.edges) : e.val ∈ M ↔ c e = i := by
    constructor
    · intro h
      obtain ⟨he, hc⟩ := (Finset.mem_filter.mp h).2
      exact hc
    · intro h
      exact Finset.mem_filter.mpr ⟨e.property, ⟨e.property, h⟩⟩
  have hm : EdgeMatching M := by
    intro e he f hf hne ht
    let E : ↥G.edges := ⟨e, hs he⟩
    let F : ↥G.edges := ⟨f, hs hf⟩
    have hne' : E ≠ F := fun h => hne (congrArg Subtype.val h)
    exact hp E F hne' ht (((hmem E).mp he).trans ((hmem F).mp hf).symm)
  let lift (e : ↥(removeEdges G M).edges) : ↥G.edges := ⟨e.val, (Finset.mem_sdiff.mp e.property).1⟩
  have hnot (e : ↥(removeEdges G M).edges) : c (lift e) ≠ i := by
    intro h
    exact (Finset.mem_sdiff.mp e.property).2 ((hmem (lift e)).mpr h)
  let C (e : ↥(removeEdges G M).edges) : Fin l :=
    ⟨if (c (lift e)).val < i.val then (c (lift e)).val else (c (lift e)).val - 1, by
      have ha := (c (lift e)).isLt
      have hi := i.isLt
      have hn : (c (lift e)).val ≠ i.val := fun h => hnot e (Fin.ext h)
      split <;> omega⟩
  refine ⟨M, hs, hm, hmem, ⟨C, ?_⟩⟩
  intro e f hne ht heq
  have hne' : lift e ≠ lift f := by
    intro h
    -- R50: project on the original graph, then transfer to the residual subtype.
    have hv : (lift e).val = (lift f).val :=
      congrArg (fun x : ↥G.edges => x.val) h
    have he : e.val = f.val := hv
    exact hne (Subtype.ext he)
  apply hp (lift e) (lift f) hne' ht
  apply removed_color_index_injective (c (lift e)) (c (lift f)) i (hnot e) (hnot f)
  exact congrArg Fin.val heq

/-- A vertex of degree below the palette misses some color, by finite cardinality. -/
theorem deficient_vertex_missing_color {n k : ℕ} (G : Graph n)
    (c : ↥G.edges → Fin k) (v : Fin n) (hd : degree G v < k) :
    ∃ i : Fin k, ∀ e : ↥G.edges, (e.val.1 = v ∨ e.val.2 = v) → c e ≠ i := by
  classical
  let A := G.edges.filter (fun e => e.1 = v ∨ e.2 = v)
  let f : ↥A → Fin k := fun e => c ⟨e.val, (Finset.mem_filter.mp e.property).1⟩
  by_contra hn
  have hf : Function.Surjective f := by
    intro i
    by_contra hi
    apply hn
    refine ⟨i, ?_⟩
    intro e he hci
    exact hi ⟨⟨e.val, Finset.mem_filter.mpr ⟨e.property, he⟩⟩, hci⟩
  have h := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_fin, Fintype.card_coe] at h
  change k ≤ degree G v at h
  omega

/-- R46: exact prescribed-exposure matching recursion for tight graphs.
For odd n, a matching of size n/2 avoiding v covers every other vertex. -/
theorem tight_prescribed_matching_iff {n l : ℕ} (G : Graph n) (v : Fin n)
    (ht : G.edges.card = (l + 1) * (n / 2)) (hd : degree G v < l + 1) :
    Colorable G (l + 1) ↔ ∃ M : Finset (Edge n), M ⊆ G.edges ∧ EdgeMatching M ∧
      M.card = n / 2 ∧ (∀ e ∈ M, e.1 ≠ v ∧ e.2 ≠ v) ∧ Colorable (removeEdges G M) l := by
  constructor
  · rintro ⟨c, hp⟩
    obtain ⟨i, hi⟩ := deficient_vertex_missing_color G c v hd
    obtain ⟨M, hs, hm, hmem, hc⟩ := color_class_strip G c hp i
    refine ⟨M, hs, hm, tight_matching_size G M hs hm ht hc, ?_, hc⟩
    intro e he
    have hci := (hmem ⟨e, hs he⟩).mp he
    exact ⟨fun h => hi ⟨e, hs he⟩ (Or.inl h) hci, fun h => hi ⟨e, hs he⟩ (Or.inr h) hci⟩
  · rintro ⟨M, _, hm, _, _, hc⟩
    exact matching_color_extension G M hm hc

/-- R41: if every non-overfull residual critical graph contains a catalog core,
and all original graphs containing such cores have verified colorings, then
safe matching existence is sufficient without a core-avoidance requirement. -/
theorem safe_or_core_extension {n l : ℕ} (G : Graph n) (M : Finset (Edge n))
    (hm : EdgeMatching M) (hno : ¬ HasOverfull (removeEdges G M) l)
    (Q : List (Graph n))
    (hcover : ∀ H : Graph n, H.edges ⊆ (removeEdges G M).edges → CriticalAt H l →
      ¬ HasOverfull H l → ∃ C ∈ Q, C.edges ⊆ H.edges)
    (hlift : ∀ C ∈ Q, C.edges ⊆ G.edges → Colorable G (l + 1)) : Colorable G (l + 1) := by
  by_cases hc : Colorable (removeEdges G M) l
  · exact matching_color_extension G M hm hc
  · obtain ⟨H, hs, hcrit⟩ := critical_core_exists n l (removeEdges G M) hc
    have hn : ¬ HasOverfull H l := fun h => hno (overfull_mono hs h)
    obtain ⟨C, hC, hsub⟩ := hcover H hs hcrit hn
    exact hlift C hC (fun _ h => removeEdges_subset G M (hs (hsub h)))

/-- R46: in an odd-order graph a full-size matching avoiding a vertex
cannot avoid any other vertex. This is a graph-level capacity argument. -/
theorem tight_matching_unique_exposure {n : ℕ} (G : Graph n) (M : Finset (Edge n))
    (v w : Fin n) (hw : w ≠ v) (hodd : n % 2 = 1)
    (hs : M ⊆ G.edges) (hm : EdgeMatching M) (hc : M.card = n / 2)
    (hv : ∀ e ∈ M, e.1 ≠ v ∧ e.2 ≠ v) :
    ∃ e ∈ M, e.1 = w ∨ e.2 = w := by
  classical
  by_contra hn
  let S := ((Finset.univ : Finset (Fin n)).erase v).erase w
  have he : inside G S ∩ M = M := by
    ext e
    constructor
    · exact fun h => (Finset.mem_inter.mp h).2
    · intro h
      have hv' := hv e h
      have h1 : e.1 ≠ w := fun h1 => hn ⟨e, h, Or.inl h1⟩
      have h2 : e.2 ≠ w := fun h2 => hn ⟨e, h, Or.inr h2⟩
      have hS1 : e.1 ∈ S := by simp [S, h1, hv'.1]
      have hS2 : e.2 ∈ S := by simp [S, h2, hv'.2]
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hs h, hS1, hS2⟩, h⟩
  have hmem : w ∈ (Finset.univ : Finset (Fin n)).erase v := by simp [hw]
  have hcard : S.card = n - 1 - 1 := by
    change (((Finset.univ : Finset (Fin n)).erase v).erase w).card = n - 1 - 1
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hcap := matching_inside_capacity G M hm S
  rw [he, hc, hcard] at hcap
  have htwo : 2 ≤ n := by
    have hvw : v.val ≠ w.val := fun h => hw (Fin.ext h.symm)
    have hvi := v.isLt
    have hwi := w.isLt
    omega
  omega

end OverfullConjecture
