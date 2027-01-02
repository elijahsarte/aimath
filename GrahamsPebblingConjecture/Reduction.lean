import Clique

/-! Discarding ordinary clique layers reduces a potential counterexample to a
smaller product. All transferred pairs are sent to the retained target layer. -/

namespace Pebbling

open Finset SimpleGraph

variable {V W I : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq I]
variable [Fintype V] [Fintype W] [Fintype I]

def pushConfig (f : V → W) (C : Config V) : Config W := ∑ v, pile (f v) (C v)

omit [DecidableEq V] [Fintype W] in
private theorem push_add (f : V → W) (C D : Config V) :
    pushConfig f (C + D) = pushConfig f C + pushConfig f D := by
  ext w
  simp only [pushConfig, Finset.sum_apply, Pi.add_apply, pile]
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl (fun v _ => by split <;> simp_all)

omit [Fintype W] in
theorem push_pile (f : V → W) (v : V) (k : ℕ) :
    pushConfig f (pile v k) = pile (f v) k := by
  unfold pushConfig
  rw [Finset.sum_eq_single v]
  · simp [pile]
  · intro a _ ha
    ext w
    simp [pile, ha]
  · simp

omit [DecidableEq V] [Fintype W] in
theorem push_sum {α : Type*} (f : V → W) (s : Finset α) (C : α → Config V) :
    pushConfig f (∑ a ∈ s, C a) = ∑ a ∈ s, pushConfig f (C a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [pushConfig, Finset.sum_apply, pile]
  | @insert a s ha ih => simp only [sum_insert ha, push_add, ih]

omit [DecidableEq V] [Fintype I] in
private theorem push_comp (f : V → W) (g : W → I) (C : Config V) :
    pushConfig g (pushConfig f C) = pushConfig (g ∘ f) C := by
  change pushConfig g (∑ v, pile (f v) (C v)) = ∑ v, pile (g (f v)) (C v)
  simp only [push_sum, push_pile]

omit [Fintype W] in
private theorem push_moves {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    {C D : Config V} (h : Moves G C D) : Moves H (pushConfig f C) (pushConfig f D) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | move R adj =>
      apply ih.tail
      rw [push_add, push_add, push_pile, push_pile]
      exact Step.move _ (f.map_rel adj)

omit [Fintype W] in
theorem Produces.map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    {C D : Config V} (h : Produces G C D) : Produces H (pushConfig f C) (pushConfig f D) := by
  obtain ⟨R, hR⟩ := h
  exact ⟨pushConfig f R, by simpa only [push_add] using push_moves f hR⟩

omit [Fintype W] in
/-- When a move's endpoints have the same image, retain the extra pebble
at that vertex in the projected sequence. -/
theorem Produces.map_allowing_collapse {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (edge : ∀ ⦃v w⦄, G.Adj v w → f v = f w ∨ H.Adj (f v) (f w))
    {C D : Config V} (h : Produces G C D) : Produces H (pushConfig f C) (pushConfig f D) := by
  have route {A B : Config V} (steps : Moves G A B) :
      Produces H (pushConfig f A) (pushConfig f B) := by
    induction steps with
    | refl => exact Produces.of_le (le_refl _)
    | tail _ next ih =>
      cases next with
      | @move rest v w adj =>
        apply ih.trans
        rw [push_add, push_add, push_pile, push_pile]
        rcases edge adj with collapsed | mapped
        · rw [collapsed]
          apply Produces.of_le
          intro z
          by_cases hz : z = f w <;> simp [pile, hz]
        · exact (Produces.of_le (le_refl _)).add (Produces.move mapped)
  obtain ⟨R, steps⟩ := h
  have mapped := route steps
  rw [push_add] at mapped
  exact mapped.trans (Produces.of_le (fun _ => Nat.le_add_right _ _))

/-- A retraction that maps edges to edges or single vertices preserves
sufficient pebbling bounds. -/
theorem sufficient_of_weak_retraction {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (lift : W → V) (section_id : Function.LeftInverse f lift)
    (edge : ∀ ⦃v w⦄, G.Adj v w → f v = f w ∨ H.Adj (f v) (f w))
    {p : ℕ} (sufficient : Sufficient G p) : Sufficient H p := by
  intro C mass r
  have lift_mass : (∑ v, pushConfig lift C v) = ∑ w, C w := by
    simp only [pushConfig, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [pile]
  have solved := sufficient (pushConfig lift C) (by rwa [lift_mass]) (lift r)
  have mapped := solved.map_allowing_collapse f edge
  have same : f ∘ lift = id := funext section_id
  have push_id : pushConfig id C = C := by
    ext w
    simp [pushConfig, Finset.sum_apply, pile]
  rw [push_comp, same, push_id, push_pile, section_id r] at mapped
  exact mapped

def layerCost (C : Config (V × I)) (i : I) := ∑ v, (C (v, i) + 1) / 2
def layerPairs (C : Config (V × I)) (i : I) := ∑ v, C (v, i) / 2

private def includeLayers (G : SimpleGraph V) (H : SimpleGraph I) (s : Finset I) :
    (G □ H.induce (s : Set I)) →g (G □ H) where
  toFun z := (z.1, z.2.val)
  map_rel' := by
    rintro ⟨v, i⟩ ⟨w, j⟩ (h | h)
    · exact Or.inl ⟨h.1, congrArg Subtype.val h.2⟩
    · exact Or.inr ⟨h.1, h.2⟩

/-- Send every available pair along a layer edge and drop the unused odd pebbles. -/
def sendLayerPairs (C : Config (V × I)) (source target : I) : Config (V × I) :=
  ∑ z, if z.2 = source then pile (z.1, target) (C z / 2) else pile z (C z)

theorem sendLayerPairs_produces (G : SimpleGraph V) (H : SimpleGraph I)
    (C : Config (V × I)) {source target : I} (edge : H.Adj source target) :
    Produces (G □ H) C (sendLayerPairs C source target) := by
  have one (z : V × I) : Produces (G □ H) (pile z (C z))
      (if z.2 = source then pile (z.1, target) (C z / 2) else pile z (C z)) := by
    obtain ⟨v, i⟩ := z
    by_cases h : i = source
    · subst i
      simp only [ite_true]
      have connected : (G □ H).Adj (v, source) (v, target) := boxProd_adj_right.mpr edge
      apply Produces.trans _ (Produces.pairs connected (C (v, source) / 2))
      apply Produces.of_le
      intro z
      by_cases hz : z = (v, source) <;> simp [pile, hz]
      omega
    · simp only [h, ite_false]
      exact Produces.of_le (le_refl _)
  have result := Produces.sum univ _ _ (fun z _ => one z)
  have original : (∑ z, pile z (C z)) = C := by ext z; simp [Finset.sum_apply, pile]
  rwa [original] at result

theorem inward_layer_route_produces (G : SimpleGraph V) (H : SimpleGraph I)
    (C : Config (V × I)) (route : List (I × I))
    (legal : ∀ e ∈ route, H.Adj e.1 e.2) :
    Produces (G □ H) C (route.foldl (fun D e => sendLayerPairs D e.1 e.2) C) := by
  induction route generalizing C with
  | nil => exact Produces.of_le (le_refl _)
  | cons e rest ih =>
    exact (sendLayerPairs_produces G H C (legal e (by simp))).trans
      (ih _ fun a ha => legal a (List.mem_cons_of_mem e ha))

omit [Fintype I] in
private theorem included_stock_le (G : SimpleGraph V) (H : SimpleGraph I)
    (s : Finset I) (F : Config (V × I)) :
    pushConfig (includeLayers G H s) (fun z => F (z.1, z.2.val)) ≤ F := by
  rintro ⟨v, i⟩
  simp only [pushConfig, Finset.sum_apply]
  change (∑ z : V × s, if (v, i) = (z.1, z.2.val) then F (z.1, z.2.val) else 0) ≤ F (v, i)
  by_cases hi : i ∈ s
  · let z : V × s := (v, ⟨i, hi⟩)
    rw [Finset.sum_eq_single z]
    · simp [z]
    · rintro ⟨w, j⟩ _ different
      have unequal : (v, i) ≠ (w, j.val) := fun same =>
        different (Prod.ext (congrArg Prod.fst same).symm (Subtype.ext (congrArg Prod.snd same).symm))
      simp [unequal]
    · simp
  · have zero (z : V × s) : ¬ (v, i) = (z.1, z.2.val) := by
      intro same
      have equal : i = z.2.val := congrArg Prod.snd same
      exact hi (equal.symm ▸ z.2.property)
    simp only [zero, ite_false, Finset.sum_const_zero, Nat.zero_le]

theorem inward_layer_retained_cap (G : SimpleGraph V) (H : SimpleGraph I)
    (s : Finset I) (r : V) (t : s) (C : Config (V × I)) (route : List (I × I))
    (legal : ∀ e ∈ route, H.Adj e.1 e.2) {needed : ℕ}
    (core : Sufficient (G □ H.induce (s : Set I)) needed)
    (bad : ¬ Solvable (G □ H) C (r, t.val)) :
    (∑ z : V × s, route.foldl (fun D e => sendLayerPairs D e.1 e.2) C (z.1, z.2.val)) < needed := by
  by_contra! enough
  let F := route.foldl (fun D e => sendLayerPairs D e.1 e.2) C
  have solved := (core (fun z => F (z.1, z.2.val)) enough (r, t)).map (includeLayers G H s)
  rw [push_pile] at solved
  exact bad ((inward_layer_route_produces G H C route legal).trans
    ((Produces.of_le (included_stock_le G H s F)).trans solved))

private def destination (s : Finset I) (gateway : I → s) (z : V × I) : V × s :=
  (z.1, if h : z.2 ∈ s then ⟨z.2, h⟩ else gateway z.2)

private def kept (s : Finset I) (C : Config (V × I)) (z : V × I) :=
  if z.2 ∈ s then C z else C z / 2

def retainedThrough (s : Finset I) (gateway : I → s) (C : Config (V × I)) : Config (V × s) :=
  ∑ z, pile (destination s gateway z) (kept s C z)

def retained (s : Finset I) (t : s) (C : Config (V × I)) : Config (V × s) :=
  retainedThrough s (fun _ => t) C

private theorem retain_through_legal (G : SimpleGraph V) (H : SimpleGraph I)
    (s : Finset I) (gateway : I → s)
    (C : Config (V × I)) (reach : ∀ i ∉ s, H.Adj i (gateway i).val) :
    Produces (G □ H) C (pushConfig (includeLayers G H s) (retainedThrough s gateway C)) := by
  have one (z : V × I) : Produces (G □ H) (pile z (C z))
      (pile ((includeLayers G H s) (destination s gateway z)) (kept s C z)) := by
    obtain ⟨v, i⟩ := z
    by_cases h : i ∈ s
    · simpa [includeLayers, destination, kept, h] using
        (Produces.of_le (G := G □ H) (le_refl (pile (v, i) (C (v, i)))))
    · have edge : (G □ H).Adj (v, i) (v, (gateway i).val) := boxProd_adj_right.mpr (reach i h)
      simp only [destination, kept, h, dite_false, ite_false]
      apply Produces.trans _ (Produces.pairs edge (C (v, i) / 2))
      apply Produces.of_le
      intro w
      by_cases hw : w = (v, i) <;> simp [pile, hw]
      omega
  have assemble := Produces.sum univ _ _ (fun z _ => one z)
  have src : (∑ z, pile z (C z)) = C := by ext w; simp [Finset.sum_apply, pile]
  rw [src] at assemble
  simpa only [retainedThrough, push_sum, push_pile] using assemble

private theorem retain_legal (G : SimpleGraph V) (H : SimpleGraph I) (s : Finset I) (t : s)
    (C : Config (V × I)) (reach : ∀ i ∉ s, H.Adj i t.val) :
    Produces (G □ H) C (pushConfig (includeLayers G H s) (retained s t C)) :=
  retain_through_legal G H s (fun _ => t) C reach

theorem retained_through_mass (s : Finset I) (gateway : I → s) (C : Config (V × I)) :
    (∑ z, retainedThrough s gateway C z) + ∑ i ∈ sᶜ, layerCost C i = ∑ z, C z := by
  have mass : (∑ z, retainedThrough s gateway C z) = ∑ z, kept s C z := by
    simp only [retainedThrough, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [pile]
  have per (i : I) : (∑ v, kept s C (v, i)) + (if i ∈ sᶜ then layerCost C i else 0) =
      ∑ v, C (v, i) := by
    by_cases h : i ∈ s
    · simp [kept, h]
    · simp only [kept, h, ite_false, mem_compl, not_false_eq_true, ite_true, layerCost,
        ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by omega)
  have total := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => per i)
  simp only [sum_add_distrib, ← Finset.sum_filter] at total
  rw [mass, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun v i => C (v, i))]
  have filtered : univ.filter (fun i => i ∈ sᶜ) = sᶜ := by ext i; simp
  rwa [filtered] at total

theorem retained_mass (s : Finset I) (t : s) (C : Config (V × I)) :
    (∑ z, retained s t C z) + ∑ i ∈ sᶜ, layerCost C i = ∑ z, C z :=
  retained_through_mass s (fun _ => t) C

omit [DecidableEq V] [DecidableEq I] in
theorem layer_ceiling_budget (C : Config (V × I)) :
    2 * (∑ i, layerCost C i) ≤ (∑ z, C z) +
      ((Finset.univ.filter fun z => C z ≠ 0).card) := by
  classical
  have layers : (∑ i, layerCost C i) = ∑ z, (C z + 1) / 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have occupied : (∑ z, if C z ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun z => C z ≠ 0).card := by
    rw [← Finset.sum_filter]
    simp
  rw [layers, Finset.mul_sum, ← occupied, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases empty : C z = 0
  · simp [empty]
  · have indicator : (if C z ≠ 0 then (1 : ℕ) else 0) = 1 := by simp [empty]
    rw [indicator]
    omega

/-- An unsolved placement must lose more than its mass surplus when the
omitted layers can send their pairs to chosen neighbors in the retained graph. -/
theorem omitted_layer_cost_of_unsolved (G : SimpleGraph V) (H : SimpleGraph I)
    (s : Finset I) (gateway : I → s) (r : V) (t : s) (C : Config (V × I))
    (needed surplus : ℕ) (size : needed + surplus ≤ ∑ z, C z)
    (reach : ∀ i ∉ s, H.Adj i (gateway i).val)
    (core : ∀ D : Config (V × s), needed ≤ ∑ z, D z → Solvable (G □ H.induce (s : Set I)) D (r, t))
    (unsolved : ¬ Solvable (G □ H) C (r, t.val)) :
    surplus < ∑ i ∈ sᶜ, layerCost C i := by
  by_contra! cheap
  have mass := retained_through_mass s gateway C
  have enough : needed ≤ ∑ z, retainedThrough s gateway C z := by omega
  have solution := (core (retainedThrough s gateway C) enough).map (includeLayers G H s)
  rw [push_pile] at solution
  exact unsolved ((retain_through_legal G H s gateway C reach).trans solution)

/-- A counterexample projects to a counterexample after one deletion and
transposition, so the next deletion can take place along the other axis. -/
theorem transpose_retained_unsolved (G : SimpleGraph V) (H : SimpleGraph I)
    (s : Finset I) (gateway : I → s) (r : V) (t : s) (C : Config (V × I))
    (reach : ∀ i ∉ s, H.Adj i (gateway i).val)
    (unsolved : ¬ Solvable (G □ H) C (r, t.val)) :
    ¬ Solvable (H.induce (s : Set I) □ G)
      (pushConfig Prod.swap (retainedThrough s gateway C)) (t, r) := by
  intro solved
  let flip := (boxProdComm (H.induce (s : Set I)) G).toHom
  have back := solved.map flip
  rw [push_pile, push_comp] at back
  have same : (flip ∘ Prod.swap : V × s → V × s) = id := by
    funext z
    cases z
    rfl
  rw [same] at back
  have push_id (D : Config (V × s)) : pushConfig id D = D := by
    ext z
    simp [pushConfig, Finset.sum_apply, pile]
  rw [push_id] at back
  have lifted := back.map (includeLayers G H s)
  rw [push_pile] at lifted
  exact unsolved ((retain_through_legal G H s gateway C reach).trans lifted)

/-- Two successive layer deletions along opposite axes have a combined cost
given by the original ceilings and the ceilings after the first transfer. -/
theorem two_axis_omitted_cost_of_unsolved (G : SimpleGraph V) (H : SimpleGraph I)
    (s : Finset I) (u : Finset V) (gateI : I → s) (gateV : V → u)
    (t : s) (r : u) (C : Config (V × I)) (needed surplus : ℕ)
    (size : needed + surplus ≤ ∑ z, C z)
    (reachI : ∀ i ∉ s, H.Adj i (gateI i).val)
    (reachV : ∀ v ∉ u, G.Adj v (gateV v).val)
    (core : ∀ D : Config (s × u), needed ≤ ∑ z, D z →
      Solvable (H.induce (s : Set I) □ G.induce (u : Set V)) D (t, r))
    (unsolved : ¬ Solvable (G □ H) C (r.val, t.val)) :
    let D := pushConfig Prod.swap (retainedThrough s gateI C)
    surplus < (∑ i ∈ sᶜ, layerCost C i) + ∑ v ∈ uᶜ, layerCost D v := by
  dsimp only
  let D := pushConfig Prod.swap (retainedThrough s gateI C)
  have swapMass : (∑ z, D z) = ∑ z, retainedThrough s gateI C z := by
    simp only [D, pushConfig, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [pile]
  have mass := retained_through_mass s gateI C
  by_contra! cheap
  change (∑ i ∈ sᶜ, layerCost C i) + (∑ v ∈ uᶜ, layerCost D v) ≤ surplus at cheap
  have projected : needed ≤ ∑ z, retainedThrough u gateV D z := by
    have final := retained_through_mass u gateV D
    omega
  have middle := transpose_retained_unsolved G H s gateI r.val t C reachI unsolved
  have solved := (core _ projected).map (includeLayers (H.induce (s : Set I)) G u)
  rw [push_pile] at solved
  exact middle ((retain_through_legal (H.induce (s : Set I)) G u gateV D reachV).trans solved)

/-- Deleting cheap columns adjacent to the target preserves the budget. A
solution in the induced product lifts to the original placement. -/
theorem retain_bound_on (G : SimpleGraph V) (H : SimpleGraph I) (s : Finset I) (t : s) (r : V)
    (p : ℕ) (C : Config (V × I)) (size : Fintype.card I * p ≤ ∑ z, C z)
    (cheap : ∀ i ∈ sᶜ, layerCost C i ≤ p) (reach : ∀ i ∉ s, H.Adj i t.val) :
    s.card * p ≤ ∑ z, retained s t C z ∧
      (Solvable (G □ H.induce (s : Set I)) (retained s t C) (r, t) →
        Solvable (G □ H) C (r, t.val)) := by
  constructor
  · have h := retained_mass s t C
    have cost : (∑ i ∈ sᶜ, layerCost C i) ≤ sᶜ.card * p := by
      simpa using sum_le_sum cheap
    have cards := congrArg (fun k : ℕ => k * p) (Finset.card_compl_add_card s)
    simp only [Nat.add_mul] at cards
    omega
  · intro good
    have h := good.map (includeLayers G H s)
    rw [push_pile] at h
    exact (retain_legal G H s t C reach).trans h

theorem retain_bound (G : SimpleGraph V) (s : Finset I) (t : s) (r : V)
    (p : ℕ) (C : Config (V × I)) (size : Fintype.card I * p ≤ ∑ z, C z)
    (cheap : ∀ i ∈ sᶜ, layerCost C i ≤ p) :
    s.card * p ≤ ∑ z, retained s t C z ∧
      (Solvable (withClique G s) (retained s t C) (r, t) →
        Solvable (withClique G I) C (r, t.val)) := by
  have reach (i : I) (outside : i ∉ s) : (⊤ : SimpleGraph I).Adj i t.val := by
    apply (top_adj _ _).mpr
    rintro rfl
    exact outside t.property
  simpa only [SimpleGraph.induce_top] using
    retain_bound_on G (⊤ : SimpleGraph I) s t r p C size cheap reach

/-- A costly omitted layer can solve immediately. If every omitted layer is
cheap, the retained rooted bound applies after sending their pairs inward. -/
theorem retained_rooted_sufficient (G : SimpleGraph V) (H : SimpleGraph I)
    (s : Finset I) (r : V) (t : s) (p : ℕ) (C : Config (V × I))
    (size : Fintype.card I * p ≤ ∑ z, C z)
    (adjacent : ∀ i ∉ s, H.Adj i t.val)
    (donor : ∀ D : Config V, p < ∑ v, (D v + 1) / 2 → Produces G D (pile r 2))
    (core : ∀ D : Config (V × s),
      s.card * p ≤ ∑ z, D z → Solvable (G □ H.induce (s : Set I)) D (r, t)) :
    Solvable (G □ H) C (r, t.val) := by
  classical
  by_contra no
  have affordable : ∀ i ∈ sᶜ, layerCost C i ≤ p := by
    intro i hi
    by_contra! expensive
    let row : Config V := fun v => C (v, i)
    have double := (donor row expensive).layer H i
    rw [layer_pile] at double
    have available : layer i row ≤ C := by
      rintro ⟨v, j⟩
      by_cases h : j = i <;> simp [layer, row, h]
    have edge : (G □ H).Adj (r, i) (r, t.val) :=
      boxProd_adj_right.mpr (adjacent i (Finset.mem_compl.mp hi))
    exact no (((Produces.of_le available).trans double).trans (Produces.move edge))
  obtain ⟨large, lifts⟩ := retain_bound_on G H s t r p C size affordable adjacent
  exact no (lifts (core _ large))

/-- A rooted two-pebbling donor condition suffices when every other layer
is adjacent to the target layer. The layers need no further edges. -/
theorem centered_product_sufficient (G : SimpleGraph V) (H : SimpleGraph I) (r : V) (t : I) (p : ℕ)
    (adjacent : ∀ i, i ≠ t → H.Adj i t)
    (base : ∀ D : Config V, p ≤ ∑ v, D v → Solvable G D r)
    (donor : ∀ D : Config V, p < ∑ v, (D v + 1) / 2 → Produces G D (pile r 2))
    (C : Config (V × I)) (size : Fintype.card I * p ≤ ∑ z, C z) : Solvable (G □ H) C (r, t) := by
  classical
  let keep : Finset I := {t}
  let focus : keep := ⟨t, by simp [keep]⟩
  apply retained_rooted_sufficient G H keep r focus p C size
    (fun i outside => adjacent i (by simpa [keep] using outside)) donor
  intro D large
  let target : Config V := fun v => D (v, focus)
  have unique (i : keep) : i = focus := by
    apply Subtype.ext
    have hi : (i : I) ∈ ({t} : Finset I) := i.property
    exact mem_singleton.mp hi
  have total : (∑ z, D z) = ∑ v, target v := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro v _
    apply Finset.sum_eq_single focus
    · intro i _ h
      exact (h (unique i)).elim
    · intro absent
      exact (absent (mem_univ focus)).elim
  have targetLarge : p ≤ ∑ v, target v := by simpa only [keep, card_singleton, one_mul, total] using large
  have ready := (base target targetLarge).layer (H.induce (keep : Set I)) focus
  have rowEq : layer focus target = D := by
    ext ⟨v, i⟩
    rw [unique i]
    simp [layer, target]
  rwa [rowEq, layer_pile] at ready

end Pebbling
