import Reduction
import Mathlib.Tactic.Linarith

/-! Common closed neighborhoods of the second factor give a rooted Class 0
criterion. The first factor can be any finite connected graph. -/

namespace Pebbling

open Finset SimpleGraph

variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]

noncomputable def closed (H : SimpleGraph I) (t : I) : Finset I := by
  classical exact univ.filter (fun i => i = t ∨ H.Adj i t)

@[simp] theorem mem_closed (H : SimpleGraph I) (i j : I) :
    i ∈ closed H j ↔ i = j ∨ H.Adj i j := by classical simp [closed]

theorem mem_closed_comm (H : SimpleGraph I) (i j : I) :
    i ∈ closed H j ↔ j ∈ closed H i := by
  simp only [mem_closed, eq_comm, H.adj_comm]

noncomputable def gathered (H : SimpleGraph I) (C : Config (V × I)) (j : I) : Config V :=
  fun v => ∑ i ∈ closed H j, C (v, i) / 2

/-- Each neighbor sends its disjoint pairs. The relay may also use its own pairs. -/
theorem gather_legal (G : SimpleGraph V) (H : SimpleGraph I) (C : Config (V × I)) (j : I) :
    Produces (G □ H) C (layer j (gathered H C j)) := by
  classical
  let delivered (z : V × I) := if z.2 ∈ closed H j then C z / 2 else 0
  have one (z : V × I) : Produces (G □ H)
      (pile z (C z)) (pile (z.1, j) (delivered z)) := by
    obtain ⟨v, i⟩ := z
    by_cases hj : i ∈ closed H j
    · simp only [delivered, hj, ite_true]
      rcases (mem_closed H i j).mp hj with rfl | adj
      · apply Produces.of_le
        intro w
        by_cases hw : w = (v, i) <;> simp [pile, hw]
        omega
      · apply Produces.trans _ (Produces.pairs (boxProd_adj_right.mpr adj) (C (v, i) / 2))
        apply Produces.of_le
        intro w
        by_cases hw : w = (v, i) <;> simp [pile, hw]
        omega
    · apply Produces.of_le
      intro w
      simp only [delivered, hj, ite_false]
      simp [pile]
  have result := Produces.sum univ _ _ (fun z _ => one z)
  have source : (∑ z, pile z (C z)) = C := by ext w; simp [Finset.sum_apply, pile]
  have dest : (∑ z : V × I, pile (z.1, j) (delivered z)) = layer j (gathered H C j) := by
    ext ⟨v, k⟩
    by_cases hk : k = j
    · subst k
      simp [Finset.sum_apply, Fintype.sum_prod_type, pile, layer, gathered]
      rw [Finset.sum_comm]
      simp [delivered, Finset.sum_filter, closed]
    · simp [Finset.sum_apply, pile, layer, Prod.ext_iff, hk]
  rwa [source, dest] at result

/-- Retain the entire receiving pile while every adjacent layer sends its pairs. -/
noncomputable def gatheredWithStock (H : SimpleGraph I) (C : Config (V × I)) (j : I) : Config V :=
  fun v => C (v, j) + gathered H (fun z => if z.2 = j then 0 else C z) j v

theorem gather_with_stock_legal (G : SimpleGraph V) (H : SimpleGraph I)
    (C : Config (V × I)) (j : I) :
    Produces (G □ H) C (layer j (gatheredWithStock H C j)) := by
  let own : Config V := fun v => C (v, j)
  let outside : Config (V × I) := fun z => if z.2 = j then 0 else C z
  have moves := (Produces.of_le (G := G □ H) (le_refl (layer j own))).add
    (gather_legal G H outside j)
  have start : layer j own + outside = C := by
    ext ⟨v, i⟩
    by_cases h : i = j <;> simp [layer, own, outside, h]
  have finish : layer j own + layer j (gathered H outside j) =
      layer j (gatheredWithStock H C j) := by
    ext ⟨v, i⟩
    by_cases h : i = j <;> simp [layer, own, outside, gatheredWithStock, h]
  rwa [start, finish] at moves

theorem gathered_target_mass_of_unsolved {G : SimpleGraph V} {H : SimpleGraph I}
    (r : V) (t : I) (p : ℕ) (C : Config (V × I))
    (one : ∀ D : Config V, p ≤ ∑ v, D v → Solvable G D r)
    (bad : ¬ Solvable (G □ H) C (r, t)) : (∑ v, gatheredWithStock H C t v) < p := by
  by_contra! enough
  have arrival := (one _ enough).layer H t
  rw [layer_pile] at arrival
  exact bad ((gather_with_stock_legal G H C t).trans arrival)

theorem gathered_donor_unsolved {G : SimpleGraph V} {H : SimpleGraph I}
    (r : V) (t j : I) (C : Config (V × I)) (edge : H.Adj j t)
    (bad : ¬ Solvable (G □ H) C (r, t)) :
    ¬ Produces G (gatheredWithStock H C j) (pile r 2) := by
  intro two
  have arrival := two.layer H j
  rw [layer_pile] at arrival
  exact bad (((gather_with_stock_legal G H C j).trans arrival).trans
    (Produces.move (boxProd_adj_right.mpr edge)))

theorem gathered_donor_cost_of_unsolved {G : SimpleGraph V} {H : SimpleGraph I}
    (r : V) (t j : I) (p : ℕ) (C : Config (V × I)) (edge : H.Adj j t)
    (two : ∀ D : Config V, p < ∑ v, (D v + 1) / 2 → Produces G D (pile r 2))
    (bad : ¬ Solvable (G □ H) C (r, t)) :
    (∑ v, (gatheredWithStock H C j v + 1) / 2) ≤ p := by
  by_contra! enough
  exact gathered_donor_unsolved r t j C edge bad (two _ enough)

omit [DecidableEq I] [Fintype I] in
/-- An additive lower bound for the ceiling cost after gathering neighbor pairs. -/
theorem gathered_ceiling_lower (sources : Finset I) (own : ℕ) (stock : I → ℕ) :
    (own + 1) / 2 + ∑ i ∈ sources, stock i / 4 ≤
      (own + (∑ i ∈ sources, stock i / 2) + 1) / 2 := by
  have twice : 2 * (∑ i ∈ sources, stock i / 4) ≤ ∑ i ∈ sources, stock i / 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by omega)
  omega

private theorem relay_cap {G : SimpleGraph V} {H : SimpleGraph I} (C : Config (V × I))
    (r : V) (t : I) (p q : ℕ)
    (one : ∀ D : Config V, p ≤ ∑ v, D v → Solvable G D r)
    (two : ∀ D : Config V, q ≤ ∑ v, D v → Produces G D (pile r 2))
    (bad : ¬ Solvable (G □ H) C (r, t)) (j : I) (hj : j ∈ closed H t) :
    (∑ i ∈ closed H j, layerPairs C i) ≤ if j = t then p - 1 else q - 1 := by
  have mass : (∑ v, gathered H C j v) = ∑ i ∈ closed H j, layerPairs C i := by
    unfold gathered layerPairs
    rw [Finset.sum_comm]
  by_cases eq : j = t
  · subst j
    simp only [ite_true]
    by_contra! large
    have moves := (one (gathered H C t) (by rw [mass]; omega)).layer H t
    rw [layer_pile] at moves
    exact bad ((gather_legal G H C t).trans moves)
  · rw [ite_eq_right eq]
    by_contra! large
    have moves := (two (gathered H C j) (by rw [mass]; omega)).layer H j
    rw [layer_pile] at moves
    exact bad (((gather_legal G H C j).trans moves).trans
      (Produces.move (boxProd_adj_right.mpr (((mem_closed H j t).mp hj).resolve_left eq))))

private theorem relay_incidences (H : SimpleGraph I) (b : I → ℕ) (t : I) :
    (∑ j ∈ closed H t, ∑ i ∈ closed H j, b i) =
      ∑ i, ((closed H t ∩ closed H i).card * b i) := by
  classical
  have pool (j : I) : (∑ i ∈ closed H j, b i) = ∑ i, if j ∈ closed H i then b i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact mem_closed_comm H i j
  simp_rw [pool]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter]
  simp

/-- In a failed placement of at least the graph order, each available relay
for a pair must have a hole. The parity identity charges every such hole to pairs. -/
private theorem holes_force_pairs {G : SimpleGraph V} {H : SimpleGraph I} (hg : G.Connected)
    (C : Config (V × I)) (r : V) (t : I) (m : ℕ)
    (common : ∀ i, m ≤ (closed H t ∩ closed H i).card)
    (size : Fintype.card V * Fintype.card I ≤ ∑ z, C z)
    (bad : ¬ Solvable (G □ H) C (r, t)) : m ≤ 2 * ∑ i, layerPairs C i := by
  classical
  have emptyRoot : C (r, t) = 0 := by
    by_contra! h
    exact bad (root_present (Nat.pos_of_ne_zero h))
  have hasPair : ∃ z, 2 ≤ C z := by
    by_contra! small
    have h := at_most_one_with_hole C (fun z => by have := small z; omega) emptyRoot
    have pos : 0 < Fintype.card (V × I) := Fintype.card_pos_iff.mpr ⟨(r, t)⟩
    rw [Fintype.card_prod] at h pos
    omega
  obtain ⟨⟨x, i⟩, hx⟩ := hasPair
  let relays := closed H t ∩ closed H i
  let odds (j : I) := ∑ v, C (v, j) % 2
  have per (j : I) : odds j + (if j ∈ relays then 1 else 0) ≤ Fintype.card V := by
    by_cases hj : j ∈ relays
    · have mem := Finset.mem_inter.mp hj
      have hole : ∃ v, C (v, j) = 0 := by
        by_contra! full
        exact bad (full_layer_route hg C
          ((mem_closed H i j).mp ((mem_closed_comm H j i).mp mem.2))
          ((mem_closed H j t).mp mem.1) hx (fun v => Nat.pos_of_ne_zero (full v)))
      obtain ⟨v, hv⟩ := hole
      have h : odds j ≤ Fintype.card V - 1 :=
        at_most_one_with_hole _ (fun _ => by omega) (x := v) (by simp [hv])
      have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      rw [ite_eq_left hj]
      omega
    · rw [ite_eq_right hj, add_zero]
      simpa using (sum_le_sum (s := (univ : Finset V)) (f := fun v => C (v, j) % 2)
        (g := fun _ => 1) (fun _ _ => by omega))
  have holes := sum_le_sum (s := univ) (fun j _ => per j)
  simp [sum_add_distrib] at holes
  have mass : (∑ z, C z) = 2 * (∑ i, layerPairs C i) + ∑ i, odds i := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [layerPairs, odds, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl (fun v _ => by omega)
  have hm : m ≤ relays.card := common i
  rw [Nat.mul_comm (Fintype.card V)] at size
  omega

/-- A common-neighborhood criterion at a single target in the product.
p and q suffice to place one and two pebbles at the specified base root. -/
theorem dense_root_sufficient {G : SimpleGraph V} {H : SimpleGraph I} (hg : G.Connected)
    (r : V) (t : I) (p q m : ℕ)
    (one : ∀ D : Config V, p ≤ ∑ v, D v → Solvable G D r)
    (two : ∀ D : Config V, q ≤ ∑ v, D v → Produces G D (pile r 2))
    (common : ∀ i, m ≤ (closed H t ∩ closed H i).card)
    (threshold : 2 * ((p - 1) + ((closed H t).card - 1) * (q - 1)) < m * m)
    (C : Config (V × I)) (size : Fintype.card V * Fintype.card I ≤ ∑ z, C z) :
    Solvable (G □ H) C (r, t) := by
  classical
  by_contra bad
  have lower := holes_force_pairs hg C r t m common size bad
  have cap := sum_le_sum (fun j hj => relay_cap C r t p q one two bad j hj)
  have ht : t ∈ closed H t := (mem_closed ..).mpr (Or.inl rfl)
  have capsum : (∑ j ∈ closed H t, if j = t then p - 1 else q - 1) =
      (p - 1) + ((closed H t).card - 1) * (q - 1) := by
    rw [← sum_erase_add (closed H t) _ ht]
    have erased : (∑ j ∈ (closed H t).erase t, if j = t then p - 1 else q - 1) =
        ∑ _ ∈ (closed H t).erase t, (q - 1) :=
      sum_congr rfl (fun _ hj => ite_eq_right (mem_erase.mp hj).1)
    simp [erased, card_erase_of_mem ht, Nat.add_comm]
  rw [capsum, relay_incidences] at cap
  have bound : m * (∑ i, layerPairs C i) ≤ (p - 1) + ((closed H t).card - 1) * (q - 1) := by
    rw [Finset.mul_sum]
    exact (sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (common i))).trans cap
  have square : m * m ≤ 2 * ((p - 1) + ((closed H t).card - 1) * (q - 1)) := by
    calc
      _ ≤ m * (2 * ∑ i, layerPairs C i) := Nat.mul_le_mul_left _ lower
      _ = 2 * (m * ∑ i, layerPairs C i) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 2 bound
  exact (Nat.not_lt_of_ge square) threshold

/-- A finite placement contains a subplacement of any prescribed smaller size. -/
theorem subconfig_of_size (C : Config V) (k : ℕ) (h : k ≤ ∑ v, C v) :
    ∃ D : Config V, D ≤ C ∧ (∑ v, D v) = k := by
  classical
  induction k generalizing C with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ k ih =>
    have nonempty : ∃ x, 0 < C x := by
      by_contra! zero
      have eq : C = 0 := funext (fun v => Nat.eq_zero_of_le_zero (zero v))
      simp [eq] at h
    obtain ⟨x, positive⟩ := nonempty
    let rest : Config V := Function.update C x (C x - 1)
    have join : rest + pile x 1 = C := by
      ext v
      by_cases hv : v = x
      · subst v
        simp [rest, pile]
        omega
      · simp [rest, pile, hv]
    have mass := congrArg (fun D : Config V => ∑ v, D v) join
    simp only [Pi.add_apply, sum_add_distrib] at mass
    simp [pile] at mass
    obtain ⟨D, le, total⟩ := ih rest (by omega)
    refine ⟨D + pile x 1, ?_, ?_⟩
    · rw [← join]
      exact fun v => Nat.add_le_add_right (le v) _
    · simp [sum_add_distrib, pile, total]

/-- Disjoint subplacements can independently realize the rooted one-pebble bound. -/
theorem two_from_double (G : SimpleGraph V) (r : V) (p : ℕ)
    (one : ∀ D : Config V, p ≤ ∑ v, D v → Solvable G D r)
    (C : Config V) (size : 2 * p ≤ ∑ v, C v) : Produces G C (pile r 2) := by
  obtain ⟨D, le, total⟩ := subconfig_of_size C p (by omega)
  have join : D + (C - D) = C := funext (fun v => Nat.add_sub_of_le (le v))
  have mass := congrArg (fun E : Config V => ∑ v, E v) join
  simp only [Pi.add_apply, sum_add_distrib, total] at mass
  have result := (one D (by omega)).add (one (C - D) (by omega))
  have pair : pile r 1 + pile r 1 = pile r 2 := by
    ext v
    by_cases hv : v = r <;> simp [pile, hv]
  simpa only [join, pair] using result

theorem dense_product_exact [Nonempty I] {G : SimpleGraph V} {H : SimpleGraph I}
    (hg : G.Connected) (p q : ℕ) (one : Sufficient G p)
    (two : ∀ (r : V) (D : Config V), q ≤ ∑ v, D v → Produces G D (pile r 2))
    (density : ∀ t, ∃ m, (∀ i, m ≤ (closed H t ∩ closed H i).card) ∧
      2 * ((p - 1) + ((closed H t).card - 1) * (q - 1)) < m * m) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  have : Nonempty V := hg.nonempty
  refine ⟨?_, fun _ hk => by simpa only [Fintype.card_prod] using order_le_sufficient hk⟩
  intro C size ⟨r, t⟩
  obtain ⟨m, common, threshold⟩ := density t
  exact dense_root_sufficient hg r t p q m (fun D h => one D h r) (two r)
    common threshold C size

private theorem common_of_missing (H : SimpleGraph I) (d : ℕ)
    (missing : ∀ i, Fintype.card I ≤ (closed H i).card + d) (i t : I) :
    (closed H t).card - d ≤ (closed H t ∩ closed H i).card := by
  have sum := card_union_add_card_inter (closed H t) (closed H i)
  have union := card_le_card (subset_univ (closed H t ∪ closed H i))
  rw [card_univ] at union
  have one := missing i
  omega

/-- If every closed neighborhood misses at most d vertices, a first factor
with one- and two-pebble bounds p and q admits an explicit linear threshold. -/
theorem bounded_complement_exact [Nonempty I] {G : SimpleGraph V} {H : SimpleGraph I}
    (hg : G.Connected) (p q d : ℕ) (pd : 0 < d) (pq : p ≤ q)
    (one : Sufficient G p)
    (two : ∀ (r : V) (D : Config V), q ≤ ∑ v, D v → Produces G D (pile r 2))
    (missing : ∀ i, Fintype.card I ≤ (closed H i).card + d)
    (large : 3 * d + 2 * (q - 1) ≤ Fintype.card I) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  apply dense_product_exact hg p q one two
  intro t
  refine ⟨(closed H t).card - d, fun i => common_of_missing H d missing i t, ?_⟩
  have card := missing t
  let extra := (closed H t).card - (2 * d + 2 * (q - 1))
  have split : (closed H t).card = 2 * d + 2 * (q - 1) + extra := by dsimp [extra]; omega
  have relay : (closed H t).card - d = d + 2 * (q - 1) + extra := by omega
  have pred : (closed H t).card - 1 + 1 = (closed H t).card := by omega
  have positive := Nat.mul_pos pd pd
  have le : p - 1 ≤ q - 1 := by omega
  rw [relay]
  nlinarith [congrArg (fun a : ℕ => a * (q - 1)) pred,
    congrArg (fun a : ℕ => a * (q - 1)) split]

/-- A graph obtained by deleting a matching from a clique has at most one
missing vertex per closed neighborhood. Its product with any connected factor
of pebbling number p is Class 0 from order 4p+1 on. -/
theorem matching_deleted_clique_exact [Nonempty I] {G : SimpleGraph V} {H : SimpleGraph I}
    (hg : G.Connected) (p : ℕ) (one : Sufficient G p)
    (matching : ∀ i, Fintype.card I ≤ (closed H i).card + 1)
    (large : 4 * p + 1 ≤ Fintype.card I) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  have : Nonempty V := hg.nonempty
  have h := order_le_sufficient one
  have pos : 0 < Fintype.card V := Fintype.card_pos
  exact bounded_complement_exact hg p (2 * p) 1 (by decide) (by omega) one
    (fun r => two_from_double G r p (fun D h => one D h r)) matching (by omega)

end Pebbling
