import EvenQuarter
import QuarterRoute

namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

theorem quarter_donate (C : Config I) {i j : V} (edge : G.Adj i j) :
    ∃ (k : ℕ) (R : Config I),
      Produces (H □ G) (layer i C) (pile (t,i) k + layer j R) ∧
      ∀ D, 4*f.weight C+f.units (D+R) ≤ 16*k+12+f.units C+4*f.weight R+f.units D := by
  have zero : layer j (0 : Config I) = 0 := by ext x; simp [layer]
  have z : f.weight 0 = 0 := by simp [weight,off]
  have b := f.bounds C
  by_cases small : 4*f.weight C ≤ 16*(C t+f.quota C)+12+f.units C
  · have h := (f.regular C).layer G i
    rw [layer_pile] at h
    exact ⟨_,0,by rw [zero,add_zero]; exact h,by intro D; rw [add_zero]; omega⟩
  unfold weight at small
  by_cases gateway : 2 ≤ C f.a ∨ 2 ≤ C f.b
  · have h := (f.gateway_bonus C (by omega) gateway).layer G i
    rw [layer_pile] at h
    exact ⟨_,0,by rw [zero,add_zero]; exact h,by intro D; rw [add_zero]; unfold weight; omega⟩
  have full : f.off C = 4*f.quota C+4 := by omega
  by_cases empty : f.units C = 0
  · obtain ⟨k,R,go,_,cost⟩ := f.even_quarter C edge full empty
    exact ⟨k,R,go,cost⟩
  by_cases both : C f.a = 1 ∧ C f.b = 1
  · have direct : f.quota C+1 ≤ arm (C f.a) (C f.i)+arm (C f.b) (C f.j) := by
      have cheap : f.units C < 4 := by omega
      unfold units quarter at cheap
      unfold arm
      unfold off at full
      split_ifs at cheap <;> omega
    have hit : Produces H C (pile t (C t+f.quota C+1)) := by
      apply route_bound f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
      unfold optimum straight
      omega
    have h := hit.layer G i
    rw [layer_pile] at h
    exact ⟨_,0,by rw [zero,add_zero]; exact h,by intro D; rw [add_zero]; unfold weight; omega⟩
  have single : C f.a + C f.b ≤ 1 := by omega
  have pair : ∃ w, (w = f.i ∨ w = f.j) ∧ 2 ≤ C w := by
    unfold off at *
    by_cases h : 2 ≤ C f.i
    · exact ⟨_,Or.inl rfl,h⟩
    exact ⟨_,Or.inr rfl,by omega⟩
  obtain ⟨w,hw,large⟩ := pair
  have away : w ≠ t := by rcases hw with rfl|rfl; exact f.it; exact f.jt
  have h := (f.donor C (by omega) w away large).layer G i
  rw [layer_add,layer_pile,layer_pile] at h
  have step : (H □ G).Adj (w,i) (w,j) := boxProd_adj_right.mpr edge
  have a := h.trans ((Produces.of_le le_rfl).add (Produces.move step))
  refine ⟨_,pile w 1,by rw [layer_pile]; exact a,?_⟩
  intro D
  have same : f.units (D+pile w 1) ≤ f.units D+1 := by
    unfold units
    have ha : (D+pile w 1) f.a = D f.a := by
      rcases hw with rfl|rfl <;> simp [pile,f.ia.ne.symm,f.aj]
    have hb : (D+pile w 1) f.b = D f.b := by
      rcases hw with rfl|rfl <;> simp [pile,f.ib.symm,f.jb.ne.symm]
    rw [ha,hb]
    apply quarter_step
    rcases hw with rfl|rfl <;> simp [pile,f.ij.ne,f.ij.ne.symm] <;> omega
  unfold weight
  rw [f.delta w away]
  omega

variable [Fintype V]
theorem quarter_sweep (S : Finset V) (ok : supported G S) (D : V → Config I) :
    ∃ Q : Config V, Produces (H □ G) (∑ x ∈ S, layer x (D x)) (pack t Q) ∧
      4*(∑ x ∈ S, f.weight (D x)) ≤ 16*(∑ x, Q x)+12*S.card+∑ x ∈ S, f.units (D x) := by
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|pos
    · refine ⟨0,?_,by simp⟩
      apply Produces.of_le
      intro z
      simp [pack,pile,Finset.sum_apply]
    obtain ⟨i,hi,j,hj,edge,choice⟩ := delete_step pos ok
    have hji := mem_erase.mpr ⟨edge.ne.symm,hj⟩
    have sc := card_erase_add_one hi
    rw [← add_sum_erase S _ hi,← add_sum_erase S (fun x => f.weight (D x)) hi,
      ← add_sum_erase S (fun x => f.units (D x)) hi]
    rcases choice with one|two
    · obtain ⟨k,R,give,bound⟩ := f.quarter_donate (D i) edge
      obtain ⟨Q,go,cost⟩ := ih _ (erase_ssubset hi) one (Function.update D j (D j+R))
      rw [update_sum _ hji D R (fun _ => f.weight) (f.weight_add _ _)] at cost
      have extra := bound (D j)
      rw [← add_sum_erase _ (fun x => f.units (Function.update D j (D j+R) x)) hji,
        Function.update_self] at cost
      rw [← add_sum_erase _ (fun x => f.units (D x)) hji]
      have tailEq : (∑ x ∈ (S.erase i).erase j, f.units (Function.update D j (D j+R) x)) =
          ∑ x ∈ (S.erase i).erase j, f.units (D x) := by
        apply sum_congr rfl
        intro x hx
        rw [Function.update_of_ne (mem_erase.mp hx).1]
      rw [tailEq] at cost
      rw [update_sum _ hji D R layer (layer_add _ _ _)] at go
      have send := give.add (Produces.of_le (G := H □ G)
        (le_refl (∑ x ∈ S.erase i, layer x (D x))))
      rw [add_assoc,add_comm (layer j R)] at send
      refine ⟨pile i k+Q,?_,?_⟩
      · rw [pack_add,pack_one]
        exact send.trans ((Produces.of_le le_rfl).add go)
      simp only [Pi.add_apply,sum_add_distrib,show (∑ x, pile i k x) = k by simp [pile]]
      omega
    obtain ⟨k,l,bound,pay⟩ := f.quarter_route (D i) (D j) edge
    obtain ⟨Q,go,cost⟩ := ih _ ((erase_ssubset hji).trans (erase_ssubset hi)) two D
    rw [← add_sum_erase _ _ hji,← add_sum_erase _ (fun x => f.weight (D x)) hji,
      ← add_sum_erase _ (fun x => f.units (D x)) hji,← add_assoc]
    refine ⟨pile i k+pile j l+Q,?_,?_⟩
    · rw [pack_add,pack_add,pack_one,pack_one]
      exact pay.add go
    have sc' := card_erase_add_one hji
    simp only [Pi.add_apply,sum_add_distrib,show (∑ x, pile i k x) = k by simp [pile],
      show (∑ x, pile j l x) = l by simp [pile]]
    omega

end Pebbling.Row.Frame
#print axioms Pebbling.Row.Frame.quarter_sweep
