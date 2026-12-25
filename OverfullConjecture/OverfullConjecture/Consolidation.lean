module

public import OverfullConjecture.Structural

@[expose] public section

namespace OverfullConjecture

/-- Remove an arbitrary set of edges without altering the vertex type. -/
def removeEdges {n : ℕ} (G : Graph n) (M : Finset (Edge n)) : Graph n :=
  ⟨G.edges \ M, fun e he => G.ordered e (Finset.mem_sdiff.mp he).1⟩

theorem removeEdges_subset {n : ℕ} (G : Graph n) (M : Finset (Edge n)) :
    (removeEdges G M).edges ⊆ G.edges := by
  intro e he
  exact (Finset.mem_sdiff.mp he).1

theorem inside_removeEdges {n : ℕ} (G : Graph n) (M : Finset (Edge n))
    (S : Finset (Fin n)) :
    inside (removeEdges G M) S = inside G S \ M := by
  ext e
  simp only [inside, removeEdges, Finset.mem_filter, Finset.mem_sdiff]
  tauto

/-- R06: every overfull witness of a deletion-critical graph has exactly one excess edge. -/
theorem critical_unit_excess {n k : ℕ} {G : Graph n}
    (hc : CriticalAt G k) {S : Finset (Fin n)} (ho : OverfullAt G k S) :
    G.edges.card = k * (S.card / 2) + 1 := by
  classical
  have hspan := critical_witness_spans_edges hc ho
  have hgt : k * (S.card / 2) < G.edges.card := by
    unfold OverfullAt at ho
    rwa [hspan] at ho
  have hpos : 0 < G.edges.card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  let H : Graph n := removeEdges G {e}
  have hsub : H.edges ⊆ G.edges := removeEdges_subset G {e}
  have hstrict : H.edges ⊂ G.edges := by
    apply Finset.ssubset_def.mpr
    refine ⟨hsub, ?_⟩
    intro hr
    have heH := hr he
    exact (Finset.mem_sdiff.mp heH).2 (Finset.mem_singleton.mpr rfl)
  have hno := coloring_no_overfull H (hc.2 H hstrict)
  have hb : (inside H S).card ≤ k * (S.card / 2) := by
    by_contra hn
    exact hno ⟨S, Nat.lt_of_not_ge hn⟩
  have hi : inside H S = G.edges \ {e} := by
    change inside (removeEdges G {e}) S = _
    rw [inside_removeEdges, hspan]
  rw [hi] at hb
  have hs : ({e} : Finset (Edge n)) ⊆ G.edges := by
    intro f hf
    have hfe := Finset.mem_singleton.mp hf
    rwa [hfe]
  have hcard := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_singleton] at hcard
  omega

/-- R06 arithmetic consequence, with the doubled-degree bound made explicit. -/
theorem critical_odd_deficiency_arithmetic (s k m D : ℕ)
    (hdeg : 2 * m + D = k * s) (he : m = k * (s / 2) + 1) :
    s % 2 = 1 ∧ D + 2 = k := by
  have hs : s = 2 * (s / 2) + s % 2 := by omega
  have hm : k * s = 2 * (k * (s / 2)) + k * (s % 2) := by
    calc
      k * s = k * (2 * (s / 2) + s % 2) := congrArg (fun x => k * x) hs
      _ = 2 * (k * (s / 2)) + k * (s % 2) := by ring
  rw [hm, he] at hdeg
  have hr : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hr with h0 | h1
  · rw [h0, Nat.mul_zero] at hdeg
    omega
  · rw [h1, Nat.mul_one] at hdeg
    exact ⟨h1, by omega⟩

/-- Graph-level bridge for the unit-excess arithmetic. The degree identity is a premise. -/
theorem critical_witness_deficiency {n k D : ℕ} {G : Graph n}
    (hc : CriticalAt G k) {S : Finset (Fin n)} (ho : OverfullAt G k S)
    (hdeg : 2 * G.edges.card + D = k * S.card) :
    S.card % 2 = 1 ∧ D + 2 = k :=
  critical_odd_deficiency_arithmetic S.card k G.edges.card D hdeg
    (critical_unit_excess hc ho)

/-- R11: removing edges partitions the internal edge count exactly. -/
theorem inside_removal_count {n : ℕ} (G : Graph n) (M : Finset (Edge n))
    (S : Finset (Fin n)) :
    (inside (removeEdges G M) S).card + (inside G S ∩ M).card = (inside G S).card := by
  have hs : inside G S ∩ M ⊆ inside G S := by
    intro e he
    exact (Finset.mem_inter.mp he).1
  have hi : inside G S \ (inside G S ∩ M) = inside G S \ M := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h := Finset.card_sdiff_add_card_eq_card hs
  rw [hi, ← inside_removeEdges] at h
  exact h

/-- Exact residual density criterion, for ALL vertex sets (including even ones).
This does not assert that a suitable matching exists. -/
theorem removal_no_overfull_iff {n : ℕ} (G : Graph n) (M : Finset (Edge n)) (l : ℕ) :
    (¬ HasOverfull (removeEdges G M) l) ↔
      ∀ S : Finset (Fin n), (inside G S).card ≤ l * (S.card / 2) + (inside G S ∩ M).card := by
  constructor
  · intro h S
    have hb : (inside (removeEdges G M) S).card ≤ l * (S.card / 2) := by
      by_contra hn
      exact h ⟨S, Nat.lt_of_not_ge hn⟩
    have hc := inside_removal_count G M S
    omega
  · intro h ho
    obtain ⟨S, hS⟩ := ho
    have hb := h S
    have hc := inside_removal_count G M S
    unfold OverfullAt at hS
    omega

/-- A matching is a set of pairwise vertex-disjoint edges. -/
def EdgeMatching {n : ℕ} (M : Finset (Edge n)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ Touch e f

/-- A residual coloring and one matching give a coloring with one extra color. -/
theorem matching_color_extension {n l : ℕ} (G : Graph n) (M : Finset (Edge n))
    (hm : EdgeMatching M) (hc : Colorable (removeEdges G M) l) : Colorable G (l + 1) := by
  classical
  obtain ⟨c, hp⟩ := hc
  let lift (e : ↥G.edges) (he : e.val ∉ M) : ↥(removeEdges G M).edges :=
    ⟨e.val, Finset.mem_sdiff.mpr ⟨e.property, he⟩⟩
  let C (e : ↥G.edges) : Fin (l + 1) :=
    if he : e.val ∈ M then ⟨l, by omega⟩
    else ⟨(c (lift e he)).val, Nat.lt_trans (c (lift e he)).isLt (by omega)⟩
  refine ⟨C, ?_⟩
  intro e f hef ht hcf
  by_cases he : e.val ∈ M <;> by_cases hf : f.val ∈ M
  · exact hm e.val he f.val hf (fun h => hef (Subtype.ext h)) ht
  · have hv := congrArg (fun x : Fin (l + 1) => x.val) hcf
    have hv' : l = (c (lift f hf)).val := by simpa only [C, dite_eq_left he, dite_eq_right hf] using hv
    have hl := (c (lift f hf)).isLt
    omega
  · have hv := congrArg (fun x : Fin (l + 1) => x.val) hcf
    have hv' : (c (lift e he)).val = l := by simpa only [C, dite_eq_right he, dite_eq_left hf] using hv
    have hl := (c (lift e he)).isLt
    omega
  · have hne : lift e he ≠ lift f hf := by
      intro hh
      exact hef (Subtype.ext (congrArg (fun x : ↥(removeEdges G M).edges => x.val) hh))
    apply hp (lift e he) (lift f hf) hne ht
    apply Fin.ext
    have hv := congrArg (fun x : Fin (l + 1) => x.val) hcf
    simpa only [C, dite_eq_right he, dite_eq_right hf] using hv

/-- A safe matching with a residual graph of strictly smaller maximum degree yields
an induction step if the residual is either below the palette by one or meets the
strict threshold. Vizing and the lower-degree converse are explicit hypotheses. -/
theorem safe_matching_induction {n l : ℕ} (G : Graph n) (M : Finset (Edge n))
    (hv : VizingUpper) (hm : EdgeMatching M)
    (hd : delta (removeEdges G M) ≤ l)
    (hno : ¬ HasOverfull (removeEdges G M) l)
    (hsmall : ∀ H : Graph n, delta H ≤ l → n < 3 * delta H →
      ¬ HasOverfull H (delta H) → Colorable H (delta H))
    (hrange : delta (removeEdges G M) < l ∨ n < 3 * delta (removeEdges G M)) :
    Colorable G (l + 1) := by
  apply matching_color_extension G M hm
  by_cases he : delta (removeEdges G M) = l
  · have hthreshold : n < 3 * delta (removeEdges G M) := by
      rcases hrange with h | h
      · omega
      · exact h
    have hn : ¬ HasOverfull (removeEdges G M) (delta (removeEdges G M)) := by
      rwa [he]
    exact colorable_palette_mono hd (hsmall _ hd hthreshold hn)
  · have hb : delta (removeEdges G M) + 1 ≤ l := by omega
    exact colorable_palette_mono hb (hv n (removeEdges G M))

/-- R07: abstract endpoint elementarity implies a missing-color capacity inequality. -/
theorem missing_injection_bound {a k : ℕ} (f : Fin a → Fin k)
    (hf : Function.Injective f) : a ≤ k := by
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin] using h

/-- R09: parity and endpoint elementarity arithmetic, assuming the missing-color count bound. -/
theorem even_support_endpoint_deficiency (D a : ℕ) (h : 2 * a ≤ D + 2) :
    2 * (a - 1) ≤ D := by omega

/-- R09: subcubic odd and even non-overfull support bounds from the structural inequalities. -/
theorem subcubic_odd_support_bound (s D : ℕ) (h : 3 ≤ D) (hdis : 3 * D ≤ s) :
    9 ≤ s := by omega

theorem subcubic_even_support_bound (s D : ℕ) (h : 4 ≤ D) (hdis : 3 * D ≤ s) :
    12 ≤ s := by omega

/-- R08: an odd cut survives deletion iff its removed crossing count fits its slack. -/
theorem safe_cut_arithmetic (k cut removed : ℕ) (hr : removed ≤ cut) :
    k - 1 ≤ cut - removed ↔ removed + (k - 1) ≤ cut := by omega

/-- R11: arithmetic core of both uncrossing arguments.
The graph partition identity and the odd-set lower bounds must be proved separately. -/
theorem tight_uncrossing_arithmetic (k a b cross : ℕ)
    (ha : k ≤ a) (hb : k ≤ b) (he : a + b + 2 * cross = 2 * k) :
    a = k ∧ b = k ∧ cross = 0 := by omega

/-- R11: three large disjoint sets cannot fit in the strict degree threshold. -/
theorem tight_packing_arithmetic (n k a b c : ℕ) (ha : k ≤ a) (hb : k ≤ b)
    (hc : k ≤ c) (hpack : a + b + c ≤ n) : ¬ n < 3 * k := by omega

/-- Color each edge partition independently when touching edges always lie in the same part. -/
theorem partition_color_glue {n l : ℕ} {ι : Type} (G : Graph n)
    (part : ↥G.edges → ι)
    (hpart : ∀ e f : ↥G.edges, Touch e.val f.val → part e = part f)
    (c : ∀ i : ι, {e : ↥G.edges // part e = i} → Fin l)
    (hp : ∀ (i : ι) (e f : {e : ↥G.edges // part e = i}),
      e.val ≠ f.val → Touch e.val.val f.val.val → c i e ≠ c i f) : Colorable G l := by
  let C : ↥G.edges → Fin l := fun e => c (part e) ⟨e, rfl⟩
  have hre (e : ↥G.edges) (i : ι) (hi : part e = i) : C e = c i ⟨e, hi⟩ := by
    subst i
    rfl
  refine ⟨C, ?_⟩
  intro e f hef ht hcf
  have hi : part f = part e := (hpart e f ht).symm
  exact hp (part e) ⟨e, rfl⟩ ⟨f, hi⟩ hef ht
    ((hre e (part e) rfl).symm.trans (hcf.trans (hre f (part e) hi)))

/-- Intersection of induced edge sets is exactly the induced intersection. -/
theorem inside_inter {n : ℕ} (G : Graph n) (A B : Finset (Fin n)) :
    inside G (A ∩ B) = inside G A ∩ inside G B := by
  ext e
  simp only [inside, Finset.mem_inter, Finset.mem_filter]
  tauto

/-- Internal edge count is supermodular on vertex subsets. -/
theorem inside_card_supermodular {n : ℕ} (G : Graph n) (A B : Finset (Fin n)) :
    (inside G A).card + (inside G B).card ≤
      (inside G (A ∩ B)).card + (inside G (A ∪ B)).card := by
  have hsub : inside G A ∪ inside G B ⊆ inside G (A ∪ B) := by
    intro e he
    rcases Finset.mem_union.mp he with ha | hb
    · obtain ⟨hg, h1, h2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hg, Finset.mem_union.mpr (Or.inl h1), Finset.mem_union.mpr (Or.inl h2)⟩
    · obtain ⟨hg, h1, h2⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hg, Finset.mem_union.mpr (Or.inr h1), Finset.mem_union.mpr (Or.inr h2)⟩
  have hc := Finset.card_le_card hsub
  have hi := Finset.card_union_add_card_inter (inside G A) (inside G B)
  rw [inside_inter]
  omega

/-- Odd-intersection uncrossing, using graph cardinalities and no-overfull soundness. -/
theorem tight_odd_intersection {n k : ℕ} (G : Graph n) (A B : Finset (Fin n))
    (hno : ¬ HasOverfull G k) (ha : A.card % 2 = 1) (hb : B.card % 2 = 1)
    (hi : (A ∩ B).card % 2 = 1)
    (hta : (inside G A).card = k * (A.card / 2))
    (htb : (inside G B).card = k * (B.card / 2)) :
    (inside G (A ∩ B)).card = k * ((A ∩ B).card / 2) ∧
      (inside G (A ∪ B)).card = k * ((A ∪ B).card / 2) := by
  have hcard := Finset.card_union_add_card_inter A B
  have hu : (A ∪ B).card % 2 = 1 := by omega
  have hhalf : A.card / 2 + B.card / 2 = (A ∩ B).card / 2 + (A ∪ B).card / 2 := by omega
  have hmul := congrArg (fun x : ℕ => k * x) hhalf
  simp only [Nat.mul_add] at hmul
  have hbound (S : Finset (Fin n)) : (inside G S).card ≤ k * (S.card / 2) := by
    by_contra hn
    exact hno ⟨S, Nat.lt_of_not_ge hn⟩
  have hI := hbound (A ∩ B)
  have hU := hbound (A ∪ B)
  have hs := inside_card_supermodular G A B
  omega

/-- R07: a color missing at both endpoints of a deleted edge extends the coloring.
The explicit premise says that no residual incident edge has that color. -/
theorem free_color_extension {n k : ℕ} (G : Graph n) (e : Edge n)
    (a : Fin k) (c : ↥(removeEdges G {e}).edges → Fin k)
    (hp : ∀ f g : ↥(removeEdges G {e}).edges,
      f ≠ g → Touch f.val g.val → c f ≠ c g)
    (hfree : ∀ f : ↥(removeEdges G {e}).edges, Touch e f.val → c f ≠ a) :
    Colorable G k := by
  classical
  let lift (f : ↥G.edges) (hf : f.val ≠ e) : ↥(removeEdges G {e}).edges :=
    ⟨f.val, Finset.mem_sdiff.mpr ⟨f.property, fun h => hf (Finset.mem_singleton.mp h)⟩⟩
  let C (f : ↥G.edges) : Fin k := if hf : f.val = e then a else c (lift f hf)
  refine ⟨C, ?_⟩
  intro f g hfg ht heq
  by_cases hf : f.val = e <;> by_cases hg : g.val = e
  · exact hfg (Subtype.ext (hf.trans hg.symm))
  · have ht' : Touch e (lift g hg).val := by
      change Touch e g.val
      rwa [hf] at ht
    apply hfree (lift g hg) ht'
    exact (by simpa only [C, dite_eq_left hf, dite_eq_right hg] using heq.symm)
  · have ht' : Touch e (lift f hf).val := by
      change Touch e f.val
      unfold Touch at ht ⊢
      rw [hg] at ht
      rcases ht with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))
    apply hfree (lift f hf) ht'
    simpa only [C, dite_eq_right hf, dite_eq_left hg] using heq
  · have hne : lift f hf ≠ lift g hg := by
      intro h
      exact hfg (Subtype.ext (congrArg (fun x : ↥(removeEdges G {e}).edges => x.val) h))
    exact hp (lift f hf) (lift g hg) hne ht (by simpa only [C, dite_eq_right hf, dite_eq_right hg] using heq)

/-- R07: the common-missing-color obstruction is unconditional for a noncolorable graph. -/
theorem no_common_free_color {n k : ℕ} (G : Graph n) (e : Edge n)
    (hbad : ¬ Colorable G k) (a : Fin k)
    (c : ↥(removeEdges G {e}).edges → Fin k)
    (hp : ∀ f g : ↥(removeEdges G {e}).edges,
      f ≠ g → Touch f.val g.val → c f ≠ c g) :
    ¬ (∀ f : ↥(removeEdges G {e}).edges, Touch e f.val → c f ≠ a) := by
  intro hfree
  exact hbad (free_color_extension G e a c hp hfree)

/-- R10: symmetric pair colors injective at each fixed endpoint give a proper coloring.
This is the algebraic-to-graph interface for cyclic complete-graph constructions. -/
theorem symmetric_endpoint_coloring {n k : ℕ} (G : Graph n)
    (c : Fin n → Fin n → Fin k)
    (hsym : ∀ u v, c u v = c v u)
    (hinj : ∀ u v w, v ≠ u → w ≠ u → c u v = c u w → v = w) :
    Colorable G k := by
  refine ⟨fun e => c e.val.1 e.val.2, ?_⟩
  intro e f hne ht hcol
  have he := G.ordered e.val e.property
  have hf := G.ordered f.val f.property
  change c e.val.1 e.val.2 = c f.val.1 f.val.2 at hcol
  unfold Touch at ht
  rcases ht with h | h | h | h
  · have hc : c e.val.1 e.val.2 = c e.val.1 f.val.2 := by
      simpa only [h] using hcol
    have h' : f.val.2 ≠ e.val.1 := by rw [h]; exact ne_of_gt hf
    have hh := hinj e.val.1 e.val.2 f.val.2 (ne_of_gt he) h' hc
    exact hne (Subtype.ext (Prod.ext h hh))
  · have hc : c e.val.1 e.val.2 = c e.val.1 f.val.1 := by
      rw [h, hsym f.val.2 f.val.1]
      rwa [h] at hcol
    have h' : f.val.1 ≠ e.val.1 := by rw [h]; exact ne_of_lt hf
    have hh := hinj e.val.1 e.val.2 f.val.1 (ne_of_gt he) h' hc
    have hlt : e.val.1 < f.val.1 := by rwa [hh] at he
    have hgt : f.val.1 < e.val.1 := by rwa [h]
    exact lt_asymm hlt hgt
  · have hc : c e.val.2 e.val.1 = c e.val.2 f.val.2 := by
      rw [hsym e.val.2 e.val.1, h]
      rwa [h] at hcol
    have h' : f.val.2 ≠ e.val.2 := by rw [h]; exact ne_of_gt hf
    have hh := hinj e.val.2 e.val.1 f.val.2 (ne_of_lt he) h' hc
    have hlt : f.val.2 < e.val.2 := by rwa [hh] at he
    have hgt : e.val.2 < f.val.2 := by rwa [h]
    exact lt_asymm hlt hgt
  · have hc : c e.val.2 e.val.1 = c e.val.2 f.val.1 := by
      calc
        c e.val.2 e.val.1 = c e.val.1 e.val.2 := hsym _ _
        _ = c f.val.1 f.val.2 := hcol
        _ = c f.val.2 f.val.1 := hsym _ _
        _ = c e.val.2 f.val.1 := congrArg (fun v : Fin n => c v f.val.1) h.symm
    have h' : f.val.1 ≠ e.val.2 := by rw [h]; exact ne_of_lt hf
    have hh := hinj e.val.2 e.val.1 f.val.1 (ne_of_lt he) h' hc
    exact hne (Subtype.ext (Prod.ext hh h))

end OverfullConjecture
