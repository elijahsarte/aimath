module

public import OverfullConjecture.Consolidation
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace OverfullConjecture

/-- R15: transport a proper coloring along an injection preserving conflicts.
The map need not preserve nonconflicts. In particular this handles restriction along a simple-graph embedding. -/
theorem coloring_transport {n m k : ℕ} (G : Graph n) (H : Graph m)
    (f : ↥G.edges → ↥H.edges) (hi : Function.Injective f)
    (ht : ∀ e g, Touch e.val g.val → Touch (f e).val (f g).val)
    (hc : Colorable H k) : Colorable G k := by
  obtain ⟨c, hp⟩ := hc
  refine ⟨fun e => c (f e), ?_⟩
  intro e g hne htouch
  exact hp (f e) (f g) (fun h => hne (hi h)) (ht e g htouch)

/-- Relabeling certificates: vertex bijection, edge bijection, and preservation
of incidence. Edge order is irrelevant to the incidence certificate. -/
structure IncidenceRelabel {n : ℕ} (G H : Graph n) where
  vertex : Fin n ≃ Fin n
  edge : ↥G.edges ≃ ↥H.edges
  incident : ∀ (e : ↥G.edges) (v : Fin n),
    (e.val.1 = v ∨ e.val.2 = v) ↔
    ((edge e).val.1 = vertex v ∨ (edge e).val.2 = vertex v)

theorem touch_iff_common_vertex {n : ℕ} (e f : Edge n) :
    Touch e f ↔ ∃ v : Fin n,
      (e.1 = v ∨ e.2 = v) ∧ (f.1 = v ∨ f.2 = v) := by
  unfold Touch
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact ⟨e.1, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨e.1, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨e.2, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨e.2, Or.inr rfl, Or.inr h.symm⟩
  · rintro ⟨v, he, hf⟩
    rcases he with he | he <;> rcases hf with hf | hf
    · exact Or.inl (he.trans hf.symm)
    · exact Or.inr (Or.inl (he.trans hf.symm))
    · exact Or.inr (Or.inr (Or.inl (he.trans hf.symm)))
    · exact Or.inr (Or.inr (Or.inr (he.trans hf.symm)))

theorem relabel_touch {n : ℕ} {G H : Graph n} (w : IncidenceRelabel G H)
    (e f : ↥G.edges) : Touch e.val f.val ↔ Touch (w.edge e).val (w.edge f).val := by
  simp only [touch_iff_common_vertex]
  constructor
  · rintro ⟨v, he, hf⟩
    exact ⟨w.vertex v, (w.incident e v).mp he, (w.incident f v).mp hf⟩
  · rintro ⟨v, he, hf⟩
    refine ⟨w.vertex.symm v, (w.incident e _).mpr ?_, (w.incident f _).mpr ?_⟩
    · simpa only [Equiv.apply_symm_apply] using he
    · simpa only [Equiv.apply_symm_apply] using hf

theorem relabel_colorable {n k : ℕ} {G H : Graph n} (w : IncidenceRelabel G H) :
    Colorable G k ↔ Colorable H k := by
  constructor
  · intro hc
    refine coloring_transport H G w.edge.symm w.edge.symm.injective ?_ hc
    intro e f h
    apply (relabel_touch w (w.edge.symm e) (w.edge.symm f)).mpr
    simpa only [Equiv.apply_symm_apply] using h
  · exact coloring_transport G H w.edge w.edge.injective
      (fun e f h => (relabel_touch w e f).mp h)

/-- Cardinality of an incidence fiber is invariant under the certificate. -/
theorem relabel_degree {n : ℕ} {G H : Graph n} (w : IncidenceRelabel G H)
    (v : Fin n) : degree G v = degree H (w.vertex v) := by
  classical
  let A := ↥(G.edges.filter (fun e => e.1 = v ∨ e.2 = v))
  let B := ↥(H.edges.filter (fun e => e.1 = w.vertex v ∨ e.2 = w.vertex v))
  let liftA (e : A) : ↥G.edges := ⟨e.val, (Finset.mem_filter.mp e.property).1⟩
  let liftB (e : B) : ↥H.edges := ⟨e.val, (Finset.mem_filter.mp e.property).1⟩
  let f (e : A) : B := ⟨(w.edge (liftA e)).val, Finset.mem_filter.mpr
    ⟨(w.edge (liftA e)).property, (w.incident (liftA e) v).mp (Finset.mem_filter.mp e.property).2⟩⟩
  let g (e : B) : A := ⟨(w.edge.symm (liftB e)).val, Finset.mem_filter.mpr
    ⟨(w.edge.symm (liftB e)).property, (w.incident (w.edge.symm (liftB e)) v).mpr
      (by simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp e.property).2)⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : w.edge (liftA a) = w.edge (liftA b) := Subtype.ext (congrArg (fun x : B => x.val) h)
    exact Subtype.ext (congrArg (fun x : ↥G.edges => x.val) (w.edge.injective he))
  have hg : Function.Injective g := by
    intro a b h
    have he : w.edge.symm (liftB a) = w.edge.symm (liftB b) := Subtype.ext (congrArg (fun x : A => x.val) h)
    exact Subtype.ext (congrArg (fun x : ↥H.edges => x.val) (w.edge.symm.injective he))
  have h1 := Fintype.card_le_of_injective f hf
  have h2 := Fintype.card_le_of_injective g hg
  have h : Fintype.card A = Fintype.card B := Nat.le_antisymm h1 h2
  simpa only [A, B, Fintype.card_coe, degree] using h

theorem relabel_delta {n : ℕ} {G H : Graph n} (w : IncidenceRelabel G H) :
    delta G = delta H := by
  unfold delta
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [relabel_degree w v]
    exact Finset.le_sup (f := degree H) (Finset.mem_univ (w.vertex v))
  · apply Finset.sup_le
    intro v _
    have h := Finset.le_sup (f := degree G) (Finset.mem_univ (w.vertex.symm v))
    rw [relabel_degree w, Equiv.apply_symm_apply] at h
    exact h

/-- Both endpoints belong to a set exactly when every incident vertex does. -/
theorem endpoints_in_iff {n : ℕ} (e : Edge n) (S : Finset (Fin n)) :
    (e.1 ∈ S ∧ e.2 ∈ S) ↔ ∀ v : Fin n, (e.1 = v ∨ e.2 = v) → v ∈ S := by
  constructor
  · rintro ⟨h1, h2⟩ v (h | h)
    · exact h ▸ h1
    · exact h ▸ h2
  · intro h
    exact ⟨h e.1 (Or.inl rfl), h e.2 (Or.inr rfl)⟩

theorem relabel_endpoint_membership {n : ℕ} {G H : Graph n} (w : IncidenceRelabel G H)
    (e : ↥G.edges) (S : Finset (Fin n)) :
    (e.val.1 ∈ S ∧ e.val.2 ∈ S) ↔
      ((w.edge e).val.1 ∈ S.map w.vertex.toEmbedding ∧
        (w.edge e).val.2 ∈ S.map w.vertex.toEmbedding) := by
  simp only [endpoints_in_iff]
  constructor
  · intro h v hv
    have hi : e.val.1 = w.vertex.symm v ∨ e.val.2 = w.vertex.symm v :=
      (w.incident e _).mpr (by simpa only [Equiv.apply_symm_apply] using hv)
    exact Finset.mem_map.mpr ⟨w.vertex.symm v, h _ hi, w.vertex.apply_symm_apply v⟩
  · intro h v hv
    obtain ⟨u, hu, he⟩ := Finset.mem_map.mp (h (w.vertex v) ((w.incident e v).mp hv))
    have huv : u = v := w.vertex.injective he
    exact huv ▸ hu

theorem relabel_inside_card {n : ℕ} {G H : Graph n} (w : IncidenceRelabel G H)
    (S : Finset (Fin n)) : (inside G S).card = (inside H (S.map w.vertex.toEmbedding)).card := by
  classical
  let A := ↥(inside G S)
  let B := ↥(inside H (S.map w.vertex.toEmbedding))
  let liftA (e : A) : ↥G.edges := ⟨e.val, (Finset.mem_filter.mp e.property).1⟩
  let liftB (e : B) : ↥H.edges := ⟨e.val, (Finset.mem_filter.mp e.property).1⟩
  let f (e : A) : B := ⟨(w.edge (liftA e)).val, Finset.mem_filter.mpr
    ⟨(w.edge (liftA e)).property, (relabel_endpoint_membership w (liftA e) S).mp (Finset.mem_filter.mp e.property).2⟩⟩
  let g (e : B) : A := ⟨(w.edge.symm (liftB e)).val, Finset.mem_filter.mpr
    ⟨(w.edge.symm (liftB e)).property, (relabel_endpoint_membership w (w.edge.symm (liftB e)) S).mpr
      (by simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp e.property).2)⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : w.edge (liftA a) = w.edge (liftA b) := Subtype.ext (congrArg (fun x : B => x.val) h)
    exact Subtype.ext (congrArg (fun x : ↥G.edges => x.val) (w.edge.injective he))
  have hg : Function.Injective g := by
    intro a b h
    have he : w.edge.symm (liftB a) = w.edge.symm (liftB b) := Subtype.ext (congrArg (fun x : A => x.val) h)
    exact Subtype.ext (congrArg (fun x : ↥H.edges => x.val) (w.edge.symm.injective he))
  have h1 := Fintype.card_le_of_injective f hf
  have h2 := Fintype.card_le_of_injective g hg
  have h : Fintype.card A = Fintype.card B := Nat.le_antisymm h1 h2
  simpa only [A, B, Fintype.card_coe] using h

theorem reverse_relabel {n : ℕ} {G H : Graph n} (w : IncidenceRelabel G H) :
    Nonempty (IncidenceRelabel H G) := by
  refine ⟨⟨w.vertex.symm, w.edge.symm, ?_⟩⟩
  intro e v
  have h := (w.incident (w.edge.symm e) (w.vertex.symm v)).symm
  simpa only [Equiv.apply_symm_apply] using h

theorem relabel_overfull {n k : ℕ} {G H : Graph n} (w : IncidenceRelabel G H) :
    HasOverfull G k ↔ HasOverfull H k := by
  have forward : ∀ (A B : Graph n), IncidenceRelabel A B → HasOverfull A k → HasOverfull B k := by
    intro A B u h
    obtain ⟨S, hs⟩ := h
    refine ⟨S.map u.vertex.toEmbedding, ?_⟩
    unfold OverfullAt at hs ⊢
    rw [Finset.card_map, ← relabel_inside_card u S]
    exact hs
  constructor
  · exact forward G H w
  · obtain ⟨v⟩ := reverse_relabel w
    exact forward H G v

/-- R15 certificate-to-converse bridge. Coverage itself is an explicit premise;
this does not claim the external atlas has been formally replayed. -/
theorem representative_converse {n : ℕ} (R : List (Graph n))
    (hcover : ∀ G : Graph n, ∃ H ∈ R, Nonempty (IncidenceRelabel G H))
    (hclass : ∀ H ∈ R, n < 3 * delta H →
      Colorable H (delta H) ∨ HasOverfull H (delta H))
    : ConverseAt n := by
  intro G hr hn
  obtain ⟨H, hm, ⟨w⟩⟩ := hcover G
  have hd := relabel_delta w
  have hrH : n < 3 * delta H := by omega
  rcases hclass H hm hrH with hc | ho
  · rw [hd]
    exact (relabel_colorable w).mpr hc
  · apply False.elim
    apply hn
    rw [hd]
    exact (relabel_overfull w).mpr ho

/-- R16/R17: color two disjoint edge parts, with only cross-conflicts left
as obligations. A shared palette permutation can be composed into either map. -/
theorem two_part_coloring {n k : ℕ} (G : Graph n) (A : Finset (Edge n))
    (c d : ↥G.edges → Fin k)
    (hc : ∀ e f : ↥G.edges, e.val ∈ A → f.val ∈ A → e ≠ f → Touch e.val f.val → c e ≠ c f)
    (hd : ∀ e f : ↥G.edges, e.val ∉ A → f.val ∉ A → e ≠ f → Touch e.val f.val → d e ≠ d f)
    (hx : ∀ e f : ↥G.edges, e.val ∈ A → f.val ∉ A → Touch e.val f.val → c e ≠ d f)
    (hy : ∀ e f : ↥G.edges, e.val ∉ A → f.val ∈ A → Touch e.val f.val → d e ≠ c f) : Colorable G k := by
  classical
  refine ⟨fun e => if e.val ∈ A then c e else d e, ?_⟩
  intro e f hn ht
  by_cases he : e.val ∈ A <;> by_cases hf : f.val ∈ A
  · simpa [he, hf] using hc e f he hf hn ht
  · simpa [he, hf] using hx e f he hf ht
  · simpa [he, hf] using hy e f he hf ht
  · simpa [he, hf] using hd e f he hf hn ht

/-- R18: every non-overfull graph has a maximal non-overfull supergraph
at the same maximum degree, preserving noncolorability when present. -/
theorem maximal_nonoverfull_extension {n : ℕ} (G : Graph n)
    (hn : ¬ HasOverfull G (delta G)) :
    ∃ H : Graph n, G.edges ⊆ H.edges ∧ delta H = delta G ∧
      (¬ HasOverfull H (delta G)) ∧
      (∀ J : Graph n, H.edges ⊂ J.edges → delta J ≤ delta G → HasOverfull J (delta G)) := by
  classical
  let N := (Finset.univ : Finset (Edge n)).card
  let P : ℕ → Prop := fun a => ∃ H : Graph n, G.edges ⊆ H.edges ∧
    delta H ≤ delta G ∧ (¬ HasOverfull H (delta G)) ∧ N - H.edges.card = a
  have hex : ∃ a, P a := ⟨N - G.edges.card, G, fun _ he => he, le_rfl, hn, rfl⟩
  obtain ⟨H, hsub, hd, hno, hcard⟩ := Nat.find_spec hex
  refine ⟨H, hsub, Nat.le_antisymm hd (delta_mono hsub), hno, ?_⟩
  intro J hj hjd
  by_contra hjno
  have hjsub := (Finset.ssubset_def.mp hj).1
  have hp : P (N - J.edges.card) := ⟨J, fun _ he => hjsub (hsub he), hjd, hjno, rfl⟩
  have hmin := Nat.find_min' hex hp
  have hlt := Finset.card_lt_card hj
  have hcap : J.edges.card ≤ N := Finset.card_le_card (Finset.subset_univ J.edges)
  omega

/-- Edge additions are blocked by a tight set containing both endpoints.
The degree cap is separate from this exact density criterion. -/
def addEdge {n : ℕ} (G : Graph n) (e : Edge n) (he : e.1 < e.2) : Graph n :=
  ⟨insert e G.edges, fun f hf => by
    rcases Finset.mem_insert.mp hf with h | h
    · simpa only [h] using he
    · exact G.ordered f h⟩

theorem inside_addEdge {n : ℕ} (G : Graph n) (e : Edge n) (he : e.1 < e.2)
    (S : Finset (Fin n)) :
    inside (addEdge G e he) S = if e.1 ∈ S ∧ e.2 ∈ S then insert e (inside G S) else inside G S := by
  classical
  by_cases h : e.1 ∈ S ∧ e.2 ∈ S
  · rw [ite_eq_left h]
    ext f
    simp only [inside, addEdge, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hf | hf, hp⟩
      · exact Or.inl hf
      · exact Or.inr ⟨hf, hp⟩
    · intro hf
      rcases hf with hf | ⟨hg, hp⟩
      · subst f
        exact ⟨Or.inl rfl, h⟩
      · exact ⟨Or.inr hg, hp⟩
  · rw [ite_eq_right h]
    ext f
    simp only [inside, addEdge, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hf | hg, hp⟩
      · subst f
        exact False.elim (h hp)
      · exact ⟨hg, hp⟩
    · rintro ⟨hg, hp⟩
      exact ⟨Or.inr hg, hp⟩

theorem edge_addition_blocked_iff {n k : ℕ} (G : Graph n) (e : Edge n)
    (he : e.1 < e.2) (hf : e ∉ G.edges) (hn : ¬ HasOverfull G k) :
    HasOverfull (addEdge G e he) k ↔ ∃ S : Finset (Fin n),
      e.1 ∈ S ∧ e.2 ∈ S ∧ (inside G S).card = k * (S.card / 2) := by
  classical
  have hb (S : Finset (Fin n)) : (inside G S).card ≤ k * (S.card / 2) := by
    by_contra h
    exact hn ⟨S, Nat.lt_of_not_ge h⟩
  have hi (S : Finset (Fin n)) : e ∉ inside G S := fun h => hf (Finset.mem_filter.mp h).1
  constructor
  · rintro ⟨S, hS⟩
    unfold OverfullAt at hS
    rw [inside_addEdge] at hS
    by_cases hs : e.1 ∈ S ∧ e.2 ∈ S
    · rw [ite_eq_left hs, Finset.card_insert_of_notMem (hi S)] at hS
      exact ⟨S, hs.1, hs.2, by have h := hb S; omega⟩
    · rw [ite_eq_right hs] at hS
      exact False.elim ((Nat.not_lt.mpr (hb S)) hS)
  · rintro ⟨S, h1, h2, ht⟩
    refine ⟨S, ?_⟩
    unfold OverfullAt
    have hs : e.1 ∈ S ∧ e.2 ∈ S := ⟨h1, h2⟩
    rw [inside_addEdge]
    rw [ite_eq_left hs, Finset.card_insert_of_notMem (hi S)]
    omega

/-- R15 pair deletion arithmetic, given the actual number of lost internal edges. -/
theorem minimal_pair_arithmetic (k s m q lost rest : ℕ)
    (hs : 2 ≤ s) (hm : m = k * (s / 2) + q)
    (hr : rest ≤ k * ((s - 2) / 2)) (hl : rest + lost = m) : k + q ≤ lost := by
  have hhalf : s / 2 = (s - 2) / 2 + 1 := by omega
  rw [hhalf, Nat.mul_add, Nat.mul_one] at hm
  omega

/-- R17: an incompatible terminal overlap lies outside the gluing interval. -/
theorem separator_overlap_obstruction (k ax ay bx byy t u : ℤ)
    (h : ¬ (ax + ay - k ≤ t - u ∧ t - u ≤ k - bx - byy)) :
    t - u < ax + ay - k ∨ k - bx - byy < t - u := by omega

/-- R18: one block's cross-incidence inequality forces the deficient count bound. -/
theorem deficient_block_count (r b k : ℕ) (hb : 1 ≤ b) (hbr : b ≤ r)
    (h : b * (r - b + 1) ≤ k) : r ≤ k := by
  have hp : b * (r - b) ≥ r - b := by
    calc
      r - b = 1 * (r - b) := by simp
      _ ≤ b * (r - b) := Nat.mul_le_mul_right _ hb
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

/-- R18 sharp quadratic bound, stated without division or truncated subtraction. -/
theorem deficiency_quadratic (r s D : ℕ) (h : D ≤ r * s) :
    4 * D ≤ (r + s) * (r + s) := by
  have hp : 4 * D ≤ 4 * (r * s) := Nat.mul_le_mul_left _ h
  by_cases hrs : r ≤ s
  · let t := s - r
    have he : s = r + t := by dsimp [t]; omega
    have hi : (r + s) * (r + s) = 4 * (r * s) + t*t := by
      calc
        (r + s) * (r + s) = (r + (r + t)) * (r + (r + t)) := congrArg (fun x : ℕ => (r + x) * (r + x)) he
        _ = 4 * (r * (r + t)) + t*t := by ring
        _ = 4 * (r * s) + t*t := by rw [← he]
    omega
  · let t := r - s
    have he : r = s + t := by dsimp [t]; omega
    have hi : (r + s) * (r + s) = 4 * (r * s) + t*t := by
      calc
        (r + s) * (r + s) = ((s + t) + s) * ((s + t) + s) := congrArg (fun x : ℕ => (x + s) * (x + s)) he
        _ = 4 * ((s + t) * s) + t*t := by ring
        _ = 4 * (r * s) + t*t := by rw [← he]
    omega

/-- R19: the sum of the three opposite-pair palette requirements is the
maximum of the four star counts and four triangle counts. -/
theorem four_vertex_multigraph_formula (a b c d e f : ℕ) :
    max a f + max b e + max c d =
      max (max (max (a+b+c) (a+d+e)) (max (b+d+f) (c+e+f)))
          (max (max (a+b+d) (a+c+e)) (max (b+c+f) (d+e+f))) := by
  omega

/-- R19: expanded odd-set capacity identity for contraction. -/
theorem contraction_capacity (k s t : ℕ) (hs : s % 2 = 1) :
    k * ((s + t) / 2) = k * (s / 2) + k * ((t + 1) / 2) := by
  have h : (s + t) / 2 = s / 2 + (t + 1) / 2 := by omega
  rw [h, Nat.mul_add]

theorem contraction_density (k s t internal quotient : ℕ) (hs : s % 2 = 1)
    (hi : internal = k * (s / 2)) (hno : internal + quotient ≤ k * ((s+t)/2)) :
    quotient ≤ k * ((t+1)/2) := by
  rw [contraction_capacity k s t hs, hi] at hno
  omega

/-- R20: Hall capacity arithmetic for a proper subset of the ports. -/
theorem cyclic_port_capacity (k t D c demand common : ℕ)
    (hct : c + D = k) (hD : t - 2 ≤ D) (ht : 3 ≤ t)
    (h : (demand + 1 ≤ c ∧ common ≤ t - 1) ∨ (demand ≤ c ∧ common ≤ t - 2)) :
    demand + common ≤ k := by omega

/-- R21: a single balancing exchange strictly reduces the squared potential.
The existence of an appropriate alternating component is a separate lemma. -/
theorem balancing_potential (a b : ℕ) (h : b + 2 ≤ a) :
    (a - 1) * (a - 1) + (b + 1) * (b + 1) < a*a + b*b := by
  have ha : a = (a - 1) + 1 := by omega
  have he : a*a = (a-1)*(a-1) + 2*(a-1) + 1 := by
    calc
      a*a = ((a-1)+1)*((a-1)+1) := congrArg (fun x : ℕ => x*x) ha
      _ = (a-1)*(a-1) + 2*(a-1) + 1 := by ring
  have hb : (b+1)*(b+1) = b*b + 2*b + 1 := by ring
  omega

/-- R21: the mixed cut of the two-new-vertex completion is large enough
provided the oriented cut-flow bound and cut identity have been established. -/
theorem regular_completion_mixed_cut (k cut flow result : ℤ)
    (hf : -cut ≤ flow ∧ flow ≤ cut) (he : result = k + cut - flow ∨ result = k + cut + flow) :
    k ≤ result := by omega

/-- R21: new-new edge budget at most one excludes parallel new-new edges. -/
theorem regular_completion_new_edge_budget (k q D m : ℕ)
    (h : D + 2*m = k*q) (hb : k*q ≤ D+2) : m ≤ 1 := by omega

/-- An injective edge numbering gives a coloring without any adjacency assumptions. -/
theorem colorable_of_edge_count {n k : ℕ} (G : Graph n) (h : G.edges.card ≤ k) :
    Colorable G k := by
  classical
  let f := Fintype.equivFin (↥G.edges)
  have hb : Fintype.card (↥G.edges) ≤ k := by simpa only [Fintype.card_coe] using h
  refine ⟨fun e => ⟨(f e).val, lt_of_lt_of_le (f e).isLt hb⟩, ?_⟩
  intro e g hne _ heq
  apply hne
  apply f.injective
  exact Fin.ext (congrArg (fun x : Fin k => x.val) heq)

/-- An unconditional finite-range result: all orders 0,1,2,3.
No enumerated certificate or Vizing upper bound is needed. -/
theorem finite_converse_four : FiniteConverse 4 := by
  intro n hn G _ hno
  have hbound : (inside G Finset.univ).card ≤ delta G * ((Finset.univ : Finset (Fin n)).card / 2) := by
    by_contra h
    exact hno ⟨Finset.univ, Nat.lt_of_not_ge h⟩
  have hi : inside G Finset.univ = G.edges := by
    ext e
    simp [inside]
  rw [hi, Finset.card_univ, Fintype.card_fin] at hbound
  have hhalf : n / 2 ≤ 1 := by omega
  have hm : delta G * (n / 2) ≤ delta G := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (delta G) hhalf
  exact colorable_of_edge_count G (le_trans hbound hm)

/-- The edge-maximal non-overfull case is sufficient for the full converse. -/
theorem maximal_nonoverfull_suffices
    (h : ∀ (n : ℕ) (H : Graph n), n < 3 * delta H →
      (¬ HasOverfull H (delta H)) →
      (∀ J : Graph n, H.edges ⊂ J.edges → delta J ≤ delta H → HasOverfull J (delta H)) →
      Colorable H (delta H)) : Conjecture := by
  apply finish_converse
  intro n G hr hn
  obtain ⟨H, hsub, hd, hno, hmax⟩ := maximal_nonoverfull_extension G hn
  have hrH : n < 3 * delta H := by omega
  have hnoH : ¬ HasOverfull H (delta H) := by rwa [hd]
  have hm : ∀ J : Graph n, H.edges ⊂ J.edges → delta J ≤ delta H → HasOverfull J (delta H) := by
    intro J hj hjd
    rw [hd] at hjd ⊢
    exact hmax J hj hjd
  have hc := h n H hrH hnoH hm
  rw [hd] at hc
  exact colorable_mono hsub hc

end OverfullConjecture
