module

public import OverfullConjecture.BatchFive
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace OverfullConjecture

/-! R57: sixth-batch consolidation. Explicit finite counting and component
closure premises are retained; no computational profile count is promoted. -/

/-- R51: low-low adjacency is permitted only under both local capacity bounds. -/
theorem joint_low_edge_capacity (k d e h g : ℕ)
    (ha : h + k + 1 ≤ d + e) (hb : g + k + 1 ≤ d + e) :
    max h g + k + 1 ≤ d + e := by
  rcases le_total h g with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

/-- R51: exact row demand plus the low and major internal degrees. -/
theorem joint_degree_budget (d h m c k s p : ℕ)
    (hl : h + m = d) (hm : s + p = k) (hcap : p + 1 ≤ c) :
    m = d - h ∧ k + 1 ≤ c + s := by omega

/-- R51: low/cross/major degree counts must agree with both handshakes. -/
theorem joint_handshake (D P T a b : ℕ)
    (hl : D = 2 * a + T) (hm : P = 2 * b + T) :
    D % 2 = P % 2 ∧ D + P = 2 * (a + b + T) := by omega

/-- R51: the two induced parts of a vertex partition are disjoint edge sets. -/
theorem joint_internal_disjoint {n : ℕ} (G : Graph n) (S : Finset (Fin n)) :
    Disjoint (inside G S) (inside G (Finset.univ \ S)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have h1 := (Finset.mem_filter.mp he).2.1
  have h2 := (Finset.mem_filter.mp hf).2.1
  exact (Finset.mem_sdiff.mp h2).2 h1

/-- R51: the cross graph and the two induced parts give exact vertex degree
accounting, using actual edge deletions rather than a profile approximation. -/
theorem joint_partition_degree_split {n : ℕ} (G : Graph n) (S : Finset (Fin n)) (v : Fin n) :
    degree (removeEdges (removeEdges G (inside G S)) (inside G (Finset.univ \ S))) v +
      ((G.edges.filter (fun e => e.1 = v ∨ e.2 = v)) ∩ inside G S).card +
      ((G.edges.filter (fun e => e.1 = v ∨ e.2 = v)) ∩ inside G (Finset.univ \ S)).card = degree G v :=
  paired_degree_removal_count G (inside G S) (inside G (Finset.univ \ S)) (joint_internal_disjoint G S) v

/-- R52: exposure size of a matching class from the endpoint count. -/
theorem exposure_size_identity (n m s : ℕ) (h : 2 * m + s = n) :
    s = n - 2 * m ∧ s % 2 = n % 2 := by omega

/-- R52: exact quotas of balanced classes, from the count and total. -/
theorem balanced_class_quota (k q r a b m : ℕ)
    (hcount : a + b = k) (hm : m = a * q + b * (q + 1))
    (hdiv : m = k * q + r) : b = r ∧ a = k - r := by
  have h := congrArg (fun z : ℕ => z * q) hcount
  simp only [Nat.add_mul] at h
  simp only [Nat.mul_add, Nat.mul_one] at hm
  omega

/-- R52: small even total deficiency gives the pair/empty class quotas. -/
theorem even_pair_exposure_quota (k D a b : ℕ)
    (hcount : a + b = k) (hdef : D = 2 * b) :
    b = D / 2 ∧ a = k - D / 2 := by omega

/-- R52: a concrete integer exposure cover has the required total mass. -/
theorem exposure_cover_mass {n k : ℕ} (x : Fin n → Fin k → ℕ)
    (a : Fin n → ℕ) (s : Fin k → ℕ)
    (hr : ∀ v, (∑ i, x v i) = a v)
    (hc : ∀ i, (∑ v, x v i) = s i) :
    (∑ v, a v) = ∑ i, s i := by
  calc
    (∑ v, a v) = ∑ v, ∑ i, x v i := Finset.sum_congr rfl (fun v _ => (hr v).symm)
    _ = ∑ i, ∑ v, x v i := Finset.sum_comm
    _ = ∑ i, s i := Finset.sum_congr rfl (fun i _ => hc i)

/-- R53: each linked pair must have a positive crossing on at least one side.
This elementary quantifier argument turns the pair conditions into a palette-wide condition. -/
theorem linked_palette_crossing {α : Type} (A B : Finset α) (c : α → ℕ)
    (h : ∀ a ∈ A, ∀ b ∈ B, 0 < c a ∨ 0 < c b) :
    (∀ a ∈ A, 0 < c a) ∨ (∀ b ∈ B, 0 < c b) := by
  classical
  by_cases ha : ∀ a ∈ A, 0 < c a
  · exact Or.inl ha
  · right
    intro b hb
    by_contra hz
    apply ha
    intro a hA
    exact (h a hA b hb).resolve_right hz

/-- R54: the crossing count of a matching has the parity of the covered shore. -/
theorem exposure_cut_parity (s e m c : ℕ) (h : 2 * m + c + e = s) :
    c % 2 = (s - e) % 2 ∧ e ≤ s := by omega

/-- R54: any positive even crossing costs two cut edges. -/
theorem positive_even_crossing (c : ℕ) (hp : 0 < c) (he : c % 2 = 0) : 2 ≤ c := by omega

/-- R54: sum a prescribed parity contribution and the extra positive-even costs. -/
theorem crossing_sum_budget {k : ℕ} (c : Fin k → ℕ) (P : Fin k → Bool)
    (hpos : ∀ i, P i = true → 0 < c i ∧ c i % 2 = 0) :
    (∑ i, c i % 2) + (∑ i, if P i then 2 else 0) ≤ ∑ i, c i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : P i = true
  · have h := hpos i hi
    simpa [hi] using (show c i % 2 + 2 ≤ c i by omega)
  · have hf : P i = false := by cases h : P i <;> simp_all
    simpa [hf] using Nat.mod_le (c i) 2

/-- R54: select the cheaper of the two required crossing palettes. -/
theorem simultaneous_cut_budget (c p a b : ℕ)
    (h : p + 2 * a ≤ c ∨ p + 2 * b ≤ c) :
    p + 2 * min a b ≤ c := by
  rcases h with ha | hb
  · have hm := min_le_left a b
    omega
  · have hm := min_le_right a b
    omega

/-- Properness as a predicate on an actual graph coloring. -/
def ProperAssignment {n k : ℕ} (G : Graph n) (c : ↥G.edges → Fin k) : Prop :=
  ∀ e f : ↥G.edges, e ≠ f → Touch e.val f.val → c e ≠ c f

/-- R53/R55: applying a palette permutation on a selected component is sound
when every touching edge outside the component is fixed by the permutation. -/
theorem component_permutation_proper {n k : ℕ} (G : Graph n)
    (c : ↥G.edges → Fin k) (hp : ProperAssignment G c)
    (P : ↥G.edges → Bool) (σ : Fin k ≃ Fin k)
    (hboundary : ∀ e f : ↥G.edges, Touch e.val f.val →
      P e = true → P f = false → σ (c f) = c f) :
    ProperAssignment G (fun e => if P e then σ (c e) else c e) := by
  intro e f hne ht heq
  have h := hp e f hne ht
  cases he : P e <;> cases hf : P f
  · exact h (by simpa [he, hf] using heq)
  · have hsym : Touch f.val e.val := by
      unfold Touch at ht ⊢
      rcases ht with h1 | h1 | h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inr (Or.inl h1.symm))
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr (Or.inr h1.symm))
    have hfix := hboundary f e hsym hf he
    have hcol : c e = σ (c f) := by simpa [he, hf] using heq
    exact h (σ.injective (hfix.trans hcol))
  · have hfix := hboundary e f ht he hf
    have hcol : σ (c e) = c f := by simpa [he, hf] using heq
    exact h (σ.injective (hcol.trans hfix.symm))
  · exact h (σ.injective (by simpa [he, hf] using heq))

/-- One certified recoloring step, with an explicit boundary-closure witness. -/
def ComponentStep {n k : ℕ} (G : Graph n) (c d : ↥G.edges → Fin k) : Prop :=
  ∃ (P : ↥G.edges → Bool) (σ : Fin k ≃ Fin k),
    (∀ e f : ↥G.edges, Touch e.val f.val → P e = true → P f = false → σ (c f) = c f) ∧
    d = (fun e => if P e then σ (c e) else c e)

/-- R55: one component permutation preserves properness. -/
theorem component_step_proper {n k : ℕ} {G : Graph n} {c d : ↥G.edges → Fin k}
    (hc : ProperAssignment G c) (hs : ComponentStep G c d) : ProperAssignment G d := by
  obtain ⟨P, σ, hb, rfl⟩ := hs
  exact component_permutation_proper G c hc P σ hb

/-- Finite sequences of certified component permutations. -/
inductive ComponentReach {n k : ℕ} (G : Graph n) (c : ↥G.edges → Fin k) :
    (↥G.edges → Fin k) → Prop where
  | base : ComponentReach G c c
  | step {d f : ↥G.edges → Fin k} : ComponentReach G c d → ComponentStep G d f → ComponentReach G c f

/-- R55: arbitrary finite recoloring sequences preserve properness. -/
theorem component_reach_proper {n k : ℕ} {G : Graph n} {c d : ↥G.edges → Fin k}
    (hc : ProperAssignment G c) (hr : ComponentReach G c d) : ProperAssignment G d := by
  induction hr with
  | base => exact hc
  | step _ hs ih => exact component_step_proper ih hs

/-- R55: an extension at any reachable state colors the original graph. -/
theorem reachable_free_color_extension {n k : ℕ} (G : Graph n) (e : Edge n)
    (c d : ↥(removeEdges G {e}).edges → Fin k) (a : Fin k)
    (hc : ProperAssignment (removeEdges G {e}) c)
    (hr : ComponentReach (removeEdges G {e}) c d)
    (hf : ∀ f : ↥(removeEdges G {e}).edges, Touch e f.val → d f ≠ a) : Colorable G k :=
  free_color_extension G e a d (component_reach_proper hc hr) hf

/-- R55: no reachable coloring of a critical deletion has a common free color. -/
theorem critical_reach_obstruction {n k : ℕ} (G : Graph n) (e : Edge n)
    (c d : ↥(removeEdges G {e}).edges → Fin k) (a : Fin k)
    (hb : ¬ Colorable G k) (hc : ProperAssignment (removeEdges G {e}) c)
    (hr : ComponentReach (removeEdges G {e}) c d) :
    ¬ (∀ f : ↥(removeEdges G {e}).edges, Touch e f.val → d f ≠ a) := by
  intro hf
  exact hb (reachable_free_color_extension G e c d a hc hr hf)

/-- R56: gluing a proper exterior assignment to an injective assignment on
an edge region. For a star all region edges touch, so injectivity is exact. -/
theorem star_assignment_glue {n k : ℕ} (G : Graph n)
    (P : ↥G.edges → Bool) (c d : ↥G.edges → Fin k)
    (hext : ∀ e f : ↥G.edges, P e = false → P f = false →
      e ≠ f → Touch e.val f.val → c e ≠ c f)
    (hstar : ∀ e f : ↥G.edges, P e = true → P f = true → e ≠ f → d e ≠ d f)
    (hcross : ∀ e f : ↥G.edges, P e = true → P f = false → Touch e.val f.val → d e ≠ c f) :
    Colorable G k := by
  refine ⟨fun e => if P e then d e else c e, ?_⟩
  intro e f hne ht heq
  cases he : P e <;> cases hf : P f
  · exact hext e f he hf hne ht (by simpa [he, hf] using heq)
  · have hsym : Touch f.val e.val := by
      unfold Touch at ht ⊢
      rcases ht with h1 | h1 | h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inr (Or.inl h1.symm))
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr (Or.inr h1.symm))
    exact hcross f e hf he hsym (by simpa [he, hf] using heq.symm)
  · exact hcross e f he hf ht (by simpa [he, hf] using heq)
  · exact hstar e f he hf hne (by simpa [he, hf] using heq)

/-- R56: when the region is a star, a valid list injection is equivalent to
an extension of the fixed exterior assignment. -/
theorem fixed_exterior_star_iff {n k : ℕ} (G : Graph n)
    (P : ↥G.edges → Bool) (c : ↥G.edges → Fin k)
    (hclique : ∀ e f : ↥G.edges, P e = true → P f = true → Touch e.val f.val) :
    (∃ d : ↥G.edges → Fin k, ProperAssignment G d ∧
      ∀ e : ↥G.edges, P e = false → d e = c e) ↔
    ((∀ e f : ↥G.edges, P e = false → P f = false → e ≠ f → Touch e.val f.val → c e ≠ c f) ∧
      ∃ d : ↥G.edges → Fin k,
        (∀ e f : ↥G.edges, P e = true → P f = true → e ≠ f → d e ≠ d f) ∧
        (∀ e f : ↥G.edges, P e = true → P f = false → Touch e.val f.val → d e ≠ c f)) := by
  constructor
  · rintro ⟨d, hp, hfix⟩
    refine ⟨?_, d, ?_, ?_⟩
    · intro e f he hf hn ht
      simpa only [hfix e he, hfix f hf] using hp e f hn ht
    · intro e f he hf hn
      exact hp e f hn (hclique e f he hf)
    · intro e f he hf ht
      have hn : e ≠ f := by
        intro h
        subst f
        simp [he] at hf
      simpa only [hfix f hf] using hp e f hn ht
  · rintro ⟨hext, d, hstar, hcross⟩
    let C : ↥G.edges → Fin k := fun e => if P e then d e else c e
    refine ⟨C, ?_, ?_⟩
    · intro e f hn ht hEq
      cases he : P e <;> cases hf : P f
      · exact hext e f he hf hn ht (by simpa [C, he, hf] using hEq)
      · have ht' : Touch f.val e.val := by
          unfold Touch at ht ⊢
          rcases ht with h | h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inr h.symm))
        exact hcross f e hf he ht' (by simpa [C, he, hf] using hEq.symm)
      · exact hcross e f he hf ht (by simpa [C, he, hf] using hEq)
      · exact hstar e f he hf hn (by simpa [C, he, hf] using hEq)
    · intro e he
      simp [C, he]

/-- Actual incident edges form the required clique for star rematching. -/
theorem incident_region_clique {n : ℕ} (G : Graph n) (x : Fin n)
    (e f : ↥G.edges) (he : e.val.1 = x ∨ e.val.2 = x)
    (hf : f.val.1 = x ∨ f.val.2 = x) : Touch e.val f.val := by
  rcases he with he | he <;> rcases hf with hf | hf
  · exact Or.inl (he.trans hf.symm)
  · exact Or.inr (Or.inl (he.trans hf.symm))
  · exact Or.inr (Or.inr (Or.inl (he.trans hf.symm)))
  · exact Or.inr (Or.inr (Or.inr (he.trans hf.symm)))

/-- R53: a component swap separating the two missing-color endpoints
would extend a deletion coloring. Closure of the chosen component is explicit. -/
theorem separated_component_extends {n k : ℕ} (G : Graph n) (uv : Edge n)
    (c : ↥(removeEdges G {uv}).edges → Fin k)
    (hp : ProperAssignment (removeEdges G {uv}) c)
    (a b : Fin k) (σ : Fin k ≃ Fin k) (hswap : σ a = b)
    (P : ↥(removeEdges G {uv}).edges → Bool)
    (hb : ∀ e f : ↥(removeEdges G {uv}).edges, Touch e.val f.val →
      P e = true → P f = false → σ (c f) = c f)
    (hu : ∀ f : ↥(removeEdges G {uv}).edges,
      (f.val.1 = uv.1 ∨ f.val.2 = uv.1) → c f ≠ a)
    (hv : ∀ f : ↥(removeEdges G {uv}).edges,
      (f.val.1 = uv.2 ∨ f.val.2 = uv.2) → c f ≠ b)
    (hsel : ∀ f : ↥(removeEdges G {uv}).edges,
      (f.val.1 = uv.1 ∨ f.val.2 = uv.1) → c f = b → P f = true)
    (hsep : ∀ f : ↥(removeEdges G {uv}).edges,
      (f.val.1 = uv.2 ∨ f.val.2 = uv.2) → P f = false) : Colorable G k := by
  let C : ↥(removeEdges G {uv}).edges → Fin k := fun f => if P f then σ (c f) else c f
  have hc : ProperAssignment (removeEdges G {uv}) C :=
    component_permutation_proper _ c hp P σ hb
  apply free_color_extension G uv b C hc
  intro f ht hEq
  have htouch : (f.val.1 = uv.1 ∨ f.val.2 = uv.1) ∨
      (f.val.1 = uv.2 ∨ f.val.2 = uv.2) := by
    unfold Touch at ht
    rcases ht with h | h | h | h
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  rcases htouch with hU | hV
  · cases hP : P f
    · have hcb : c f = b := by simpa [C, hP] using hEq
      have ht' := hsel f hU hcb
      simp [hP] at ht'
    · have hs : σ (c f) = b := by simpa [C, hP] using hEq
      exact hu f hU (σ.injective (hs.trans hswap.symm))
  · exact hv f hV (by simpa [C, hsep f hV] using hEq)

/-- Finite union of the available lists on a row subset. -/
def listPalette {α β : Type} [DecidableEq β] (L : α → Finset β) (S : Finset α) : Finset β :=
  S.biUnion L

/-- R56: a one-hole assignment proves Hall lower bounds by explicit injection. -/
theorem one_hole_hall_lower {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (S : Finset α) (y : α) (f : α → β)
    (hf : ∀ i ∈ S, i ≠ y → f i ∈ L i)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, i ≠ y → j ≠ y → f i = f j → i = j) :
    (S.erase y).card ≤ (listPalette L S).card := by
  let g : ↥(S.erase y) → ↥(listPalette L S) := fun i =>
    ⟨f i.val, Finset.mem_biUnion.mpr ⟨i.val, (Finset.mem_erase.mp i.property).2,
      hf i.val (Finset.mem_erase.mp i.property).2 (Finset.mem_erase.mp i.property).1⟩⟩
  have hg : Function.Injective g := by
    intro i j h
    apply Subtype.ext
    exact hinj i.val (Finset.mem_erase.mp i.property).2 j.val (Finset.mem_erase.mp j.property).2
      (Finset.mem_erase.mp i.property).1 (Finset.mem_erase.mp j.property).1
      (congrArg (fun z : ↥(listPalette L S) => z.val) h)
  have h := Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_coe] using h

/-- R56: any deficient row contains the unmatched row and has defect exactly one. -/
theorem one_hole_deficient_row {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (S : Finset α) (y : α)
    (hl : (S.erase y).card ≤ (listPalette L S).card)
    (hd : (listPalette L S).card < S.card) :
    y ∈ S ∧ (listPalette L S).card + 1 = S.card := by
  by_cases hy : y ∈ S
  · have hcard := Finset.card_erase_of_mem hy
    exact ⟨hy, by omega⟩
  · have he : S.erase y = S := by
      ext a
      simp only [Finset.mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨fun hEq => hy (hEq ▸ h), h⟩⟩
    rw [he] at hl
    omega

/-- R56: list-union cardinality is submodular. -/
theorem list_palette_submodular {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (A B : Finset α) :
    (listPalette L (A ∩ B)).card + (listPalette L (A ∪ B)).card ≤
      (listPalette L A).card + (listPalette L B).card := by
  have hu : listPalette L (A ∪ B) = listPalette L A ∪ listPalette L B := by
    ext b
    simp only [listPalette, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨a, hab, hl⟩
      rcases hab with ha | hb
      · exact Or.inl ⟨a, ha, hl⟩
      · exact Or.inr ⟨a, hb, hl⟩
    · rintro (⟨a, ha, hl⟩ | ⟨a, hb, hl⟩)
      · exact ⟨a, Or.inl ha, hl⟩
      · exact ⟨a, Or.inr hb, hl⟩
  have hi : listPalette L (A ∩ B) ⊆ listPalette L A ∩ listPalette L B := by
    intro b hb
    obtain ⟨a, ha, hl⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨hA, hB⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, hA, hl⟩,
      Finset.mem_biUnion.mpr ⟨a, hB, hl⟩⟩
  have hc := Finset.card_le_card hi
  have h := Finset.card_union_add_card_inter (listPalette L A) (listPalette L B)
  rw [hu]
  omega

/-- R56: deficient rows are intersection-closed under the one-hole lower bound. -/
theorem one_hole_deficient_inter {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (A B : Finset α)
    (hu : (A ∪ B).card ≤ (listPalette L (A ∪ B)).card + 1)
    (ha : (listPalette L A).card < A.card) (hb : (listPalette L B).card < B.card) :
    (listPalette L (A ∩ B)).card < (A ∩ B).card := by
  have h := list_palette_submodular L A B
  have hcard := Finset.card_union_add_card_inter A B
  omega

/-- R56: a minimum-cardinality deficient row is contained in all deficient rows.
The hypothesis is the one-hole lower bound, not a Hall theorem axiom. -/
theorem least_hall_obstruction {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (N : Finset α)
    (hl : ∀ S : Finset α, S ⊆ N → S.card ≤ (listPalette L S).card + 1)
    (hex : ∃ S : Finset α, S ⊆ N ∧ (listPalette L S).card < S.card) :
    ∃ R : Finset α, R ⊆ N ∧ (listPalette L R).card + 1 = R.card ∧
      ∀ S : Finset α, S ⊆ N → (listPalette L S).card < S.card → R ⊆ S := by
  classical
  let P : ℕ → Prop := fun a => ∃ S : Finset α, S ⊆ N ∧ (listPalette L S).card < S.card ∧ S.card = a
  obtain ⟨S, hS, hd⟩ := hex
  have he : ∃ a, P a := ⟨S.card, S, hS, hd, rfl⟩
  obtain ⟨R, hR, hbad, hcard⟩ := Nat.find_spec he
  refine ⟨R, hR, by have h := hl R hR; omega, ?_⟩
  intro T hT ht
  have hu : R ∪ T ⊆ N := by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (fun h => hR h) (fun h => hT h)
  have hi : R ∩ T ⊆ N := fun _ h => hR (Finset.mem_inter.mp h).1
  have hdef := one_hole_deficient_inter L R T (hl _ hu) hbad ht
  have hmin := Nat.find_min' he (show P (R ∩ T).card from ⟨R ∩ T, hi, hdef, rfl⟩)
  have hsub : R ∩ T ⊆ R := fun _ h => (Finset.mem_inter.mp h).1
  intro a ha
  by_contra hn
  have hstrict : R ∩ T ⊂ R := by
    apply Finset.ssubset_def.mpr
    refine ⟨hsub, ?_⟩
    intro hrev
    exact hn (Finset.mem_inter.mp (hrev ha)).2
  have hlt := Finset.card_lt_card hstrict
  omega

/-- R56: derive the least obstruction directly from a concrete partial injection
and one deficient subset. No additional uniform Hall lower-bound premise. -/
theorem least_hall_from_partial {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (N : Finset α) (y : α) (f : α → β)
    (hf : ∀ i ∈ N, i ≠ y → f i ∈ L i)
    (hinj : ∀ i ∈ N, ∀ j ∈ N, i ≠ y → j ≠ y → f i = f j → i = j)
    (hex : ∃ S : Finset α, S ⊆ N ∧ (listPalette L S).card < S.card) :
    ∃ R : Finset α, R ⊆ N ∧ y ∈ R ∧ (listPalette L R).card + 1 = R.card ∧
      ∀ S : Finset α, S ⊆ N → (listPalette L S).card < S.card → R ⊆ S := by
  have hLower (S : Finset α) (hS : S ⊆ N) :
      (S.erase y).card ≤ (listPalette L S).card :=
    one_hole_hall_lower L S y f (fun i hi hn => hf i (hS hi) hn)
      (fun i hi j hj hni hnj he => hinj i (hS hi) j (hS hj) hni hnj he)
  have hl (S : Finset α) (hS : S ⊆ N) : S.card ≤ (listPalette L S).card + 1 := by
    have h := hLower S hS
    by_cases hy : y ∈ S
    · have hc := Finset.card_erase_of_mem hy
      omega
    · have he : S.erase y = S := by
        ext a
        simp only [Finset.mem_erase]
        exact ⟨fun h' => h'.2, fun h' => ⟨fun hEq => hy (hEq ▸ h'), h'⟩⟩
      rw [he] at h
      omega
  obtain ⟨R, hR, hcard, hleast⟩ := least_hall_obstruction L N hl hex
  have hd : (listPalette L R).card < R.card := by omega
  have hy := (one_hole_deficient_row L R y (hLower R hR) hd).1
  exact ⟨R, hR, hy, hcard, hleast⟩

/-- R56: all alternative holes must lie in the fixed deficient row. -/
theorem hall_obstruction_contains_hole {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (R : Finset α) (y : α) (f : α → β)
    (hf : ∀ i ∈ R, i ≠ y → f i ∈ L i)
    (hinj : ∀ i ∈ R, ∀ j ∈ R, i ≠ y → j ≠ y → f i = f j → i = j)
    (hd : (listPalette L R).card < R.card) : y ∈ R :=
  (one_hole_deficient_row L R y (one_hole_hall_lower L R y f hf hinj) hd).1

/-- R56: a row list lies in the union palette of any subset containing that row. -/
theorem list_palette_member_bound {α β : Type} [DecidableEq β]
    (L : α → Finset β) (R : Finset α) (v : α) (hv : v ∈ R) :
    (L v).card ≤ (listPalette L R).card := by
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨v, hv, ha⟩

/-- R56: the complementary palette has the exact claimed cardinality and is
unavailable at every row of the Hall obstruction. -/
theorem star_hall_palette_complement {α : Type} {k : ℕ}
    (L : α → Finset (Fin k)) (R : Finset α)
    (h : (listPalette L R).card + 1 = R.card) :
    ((Finset.univ : Finset (Fin k)) \ listPalette L R).card + R.card = k + 1 ∧
      ∀ a ∈ ((Finset.univ : Finset (Fin k)) \ listPalette L R), ∀ v ∈ R, a ∉ L v := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (listPalette L R))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  refine ⟨by omega, ?_⟩
  intro a ha v hv hv'
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr ⟨v, hv, hv'⟩)

/-- R56: Hall obstruction implies the neighbor-degree and palette-complement bounds. -/
theorem star_hall_degree_budget (k r d l u : ℕ)
    (hlist : l + d = k + 1) (hsub : l ≤ u) (hu : u + 1 = r) (hk : u ≤ k) :
    k + 2 ≤ d + r ∧ (k - u) + r = k + 1 := by omega

/-- R56: each exterior class saturating an odd shore must cross it. -/
theorem star_saturating_odd_crossing (s m c : ℕ)
    (hodd : s % 2 = 1) (h : 2 * m + c = s) : 1 ≤ c := by omega

/-- R56: summing the disjoint saturating classes gives the odd-cut lower bound. -/
theorem star_saturating_cut_budget {p : ℕ} (c : Fin p → ℕ) (cut : ℕ)
    (hpos : ∀ i, 1 ≤ c i) (hsum : (∑ i, c i) ≤ cut) : p ≤ cut := by
  have h : (∑ _i : Fin p, 1) ≤ ∑ i, c i := Finset.sum_le_sum (fun i _ => hpos i)
  have hp : (∑ _i : Fin p, 1) = p := by simp
  omega

end OverfullConjecture
