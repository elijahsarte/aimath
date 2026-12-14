import DenseFan

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]

def RootCodegree (G : SimpleGraph V) (r : V) (k : ℕ) : Prop :=
  ∀ x, x ≠ r → ¬ G.Adj x r →
    ∃ A : Finset V, k ≤ A.card ∧ ∀ a ∈ A, G.Adj x a ∧ G.Adj a r

private theorem short_path {G : SimpleGraph V} {r x : V} {k : ℕ}
    (deg : RootCodegree G r k) (S : Finset V) (large : Fintype.card V < S.card + k)
    (ne : x ≠ r) :
    ∃ p : G.Walk x r, p.IsPath ∧ ∃ a, G.Adj a r ∧ (G.Adj x r → a = x) ∧
      ∀ z ∈ p.support.dropLast, z = x ∨ (z = a ∧ z ∈ S) := by
  classical
  by_cases h : G.Adj x r
  · refine ⟨.cons h .nil, ?_, x, h, fun _ => rfl, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      simp [ne]
    · simp
  obtain ⟨A,card,adj⟩ := deg x ne h
  have inter : (A ∩ S).Nonempty := by
    have := card_union_add_card_inter A S
    have up := card_le_univ (A ∪ S)
    rw [← card_pos]
    omega
  obtain ⟨a,ha⟩ := inter
  obtain ⟨left,right⟩ := adj a (mem_inter.mp ha).1
  refine ⟨.cons left (.cons right .nil), ?_, a, right, fun e => (h e).elim, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp [ne,left.ne,right.ne]
  · simp [List.dropLast, (mem_inter.mp ha).2]

theorem RootCodegree.fan {G : SimpleGraph V} {r : V} {k : ℕ}
    (deg : RootCodegree G r k) : DenseFan G r k := by
  intro S large
  constructor
  · intro _ x hx
    by_cases eq : x = r
    · subst x
      exact ⟨.nil, by simp, by simp⟩
    obtain ⟨p,hp,_,_,_,route⟩ := short_path deg S large eq
    exact ⟨p,hp,fun z hz => (route z hz).elim (fun e => e.symm ▸ hx) And.right⟩
  intro hr x hx y hy
  have avoid (v : V) : Fintype.card V < ((insert r S).erase v).card + k := by
    rw [card_erase_eq_ite,card_insert_of_notMem hr]
    split <;> omega
  have clean {z v : V} (adj : G.Adj z r) (h : z ∈ (insert r S).erase v) :
      z ≠ v ∧ z ∈ S := by
    simpa [adj.ne] using h
  obtain ⟨p,hp,a,ar,ax,first⟩ := short_path deg _ (avoid y)
    (show x ≠ r from fun e => hr (e ▸ hx))
  obtain ⟨q,hq,b,br,_,second⟩ := short_path deg _ (avoid a)
    (show y ≠ r from fun e => hr (e ▸ hy))
  refine ⟨p,q,hp,hq,?_,?_⟩
  · intro z hz hw
    rcases first z hz with rfl | ⟨rfl,ha⟩
    · rcases second _ hw with e | ⟨e,hb⟩
      · exact ⟨rfl,e⟩
      · subst b
        exact ((clean br hb).1 (ax br).symm).elim
    · rcases second _ hw with e | ⟨e,hb⟩
      · exact ((clean ar ha).1 e).elim
      · subst b
        exact ((clean br hb).1 rfl).elim
  · intro z h
    rcases h with h|h
    · exact (first z h).elim (fun e => e.symm ▸ hx) (fun h => (clean (h.1.symm ▸ ar) h.2).2)
    · exact (second z h).elim (fun e => e.symm ▸ hy) (fun h => (clean (h.1.symm ▸ br) h.2).2)

theorem RootCodegree.cheap {G : SimpleGraph V} {r : V} {k : ℕ}
    (deg : RootCodegree G r k) (hk : 2 ≤ k) (C : Config V)
    (size : Fintype.card V ≤ ∑ v, C v) :
    ∃ D : Config V, D ≤ C ∧ (∑ x, D x) ≤ 4 ∧ Solvable G D r := by
  classical
  by_contra bad
  have zero : C r = 0 := by
    by_contra! pos
    refine bad ⟨pile r 1, ?_, by simp [pile], Produces.of_le le_rfl⟩
    intro z
    by_cases e : z = r <;> simp [pile,e]
    omega
  have join (a : V) : pile a 1 + pile a 1 = pile a 2 := by
    ext z
    by_cases e : z = a <;> simp [pile,e]
  let P := fun x a => 2 ≤ C x ∧ G.Adj x a ∧ G.Adj a r
  have hole {x a} (h : P x a) : C a = 0 := by
    obtain ⟨hx,e,f⟩ := h
    by_contra! pos
    refine bad ⟨pile x 2 + pile a 1, ?_, by simp [Pi.add_apply,sum_add_distrib,pile], ?_⟩
    · intro z
      have := e.ne
      by_cases i : z = x <;> by_cases j : z = a <;> simp [pile,i,j] <;> grind
    · have route := (Produces.move e).add (Produces.of_le (le_refl (pile a 1)))
      rw [join] at route
      exact route.trans (Produces.move f)
  have clash {x y a} (h : P x a) (j : P y a) : x = y ∧ C x ≤ 3 := by
    by_contra fail
    refine bad ⟨pile x 2 + pile y 2, ?_, by simp [Pi.add_apply,sum_add_distrib,pile], ?_⟩
    · intro z
      have := h.1
      have := j.1
      by_cases i : z = x <;> by_cases u : z = y <;> simp [pile,i,u] <;> grind
    · have route := (Produces.move h.2.1).add (Produces.move j.2.1)
      rw [join] at route
      exact route.trans (Produces.move h.2.2)
  let w := fun x a => if P x a then 1 else 0
  have charge (x : V) : C x + (∑ y, w y x) + (if x = r then 1 else 0) ≤
      1 + ∑ a, w x a := by
    by_cases incoming : ∃ y, P y x
    · obtain ⟨y,hy⟩ := incoming
      have small : (∑ z, w z x) ≤ 1 := by
        calc
          _ ≤ ∑ z : V, if z = y then 1 else 0 := by
            apply sum_le_sum
            intro z _
            by_cases h : P z x
            · simp [w,(clash h hy).1,hy]
            · simp [w,h]
          _ = 1 := by simp
      rw [hole hy, ite_eq_right hy.2.2.ne]
      omega
    push Not at incoming
    have clear : (∑ y, w y x) = 0 := sum_eq_zero fun y _ => ite_eq_right (incoming y)
    rw [clear]
    by_cases eq : x = r
    · subst x; simp [zero]
    rw [ite_eq_right eq]
    by_cases pair : 2 ≤ C x
    · have far : ¬ G.Adj x r := by
        intro e
        refine bad ⟨pile x 2, ?_, by simp [pile], Produces.move e⟩
        intro z
        by_cases hz : z = x <;> simp [pile,hz,pair]
      obtain ⟨A,card,adj⟩ := deg x eq far
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
      have h : P x a := ⟨pair,adj a ha⟩
      have cap := (clash h h).2
      have lower : A.card ≤ ∑ b, w x b := by
        rw [card_eq_sum_ones]
        have id : (∑ b ∈ A, 1) = ∑ b ∈ A, w x b := sum_congr rfl fun b hb =>
          (ite_eq_left (show P x b from ⟨pair,adj b hb⟩)).symm
        rw [id]
        exact sum_le_sum_of_subset (subset_univ A)
      omega
    omega
  have total := sum_le_sum (s := univ) (fun x _ => charge x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,smul_eq_mul,
    mul_one] at total
  rw [sum_comm (f := fun x y => w y x)] at total
  omega

theorem RootCodegree.base {G : SimpleGraph V} {r : V} {k : ℕ}
    (deg : RootCodegree G r k) (hk : 2 ≤ k) (C : Config V)
    (size : Fintype.card V ≤ ∑ v, C v) : Solvable G C r := by
  obtain ⟨_,le,_,route⟩ := deg.cheap hk C size
  exact (Produces.of_le le).trans route

theorem codegree_clique_exact [Nonempty V] [Nonempty I] {G : SimpleGraph V} {k : ℕ}
    (deg : ∀ r, RootCodegree G r k) (hk : 2 ≤ k) (upper : k ≤ Fintype.card V)
    (large : Fintype.card V ≤ (Fintype.card I - 1) * k + 1) :
    HasPebblingNumber (withClique G I) (Fintype.card V * Fintype.card I) := by
  have base : Sufficient G (Fintype.card V + 0) := fun C h r => (deg r).base hk C h
  refine ⟨graham_dense_clique base (fun r => (deg r).fan.double) upper (by simpa), ?_⟩
  intro p hp
  simpa only [Fintype.card_prod] using order_le_sufficient hp

end Pebbling

#print axioms Pebbling.codegree_clique_exact
