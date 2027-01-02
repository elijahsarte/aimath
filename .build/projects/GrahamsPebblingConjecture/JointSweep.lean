import JointPair

namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

theorem joint_donate (C : Config I) {i j : V} (edge : G.Adj i j) :
    ∃ (k : ℕ) (R : Config I),
      Produces (H □ G) (layer i C) (pile (t,i) k + layer j R) ∧
      f.weight C ≤ 4*k+3+f.joint C+f.weight R ∧
      ∀ D, f.joint (D+R) = f.joint D := by
  have zero : layer j (0 : Config I) = 0 := by ext x; simp [layer]
  have z : f.weight 0 = 0 := by simp [weight,off]
  have b := f.bounds C
  by_cases small : f.weight C ≤ 4*(C t+f.quota C)+3+f.joint C
  · have h := (f.regular C).layer G i
    rw [layer_pile] at h
    exact ⟨_,0,by rw [zero,add_zero]; exact h,by omega,by simp⟩
  unfold weight at small
  by_cases gateway : 2 ≤ C f.a ∨ 2 ≤ C f.b
  · have h := (f.gateway_bonus C (by omega) gateway).layer G i
    rw [layer_pile] at h
    exact ⟨_,0,by rw [zero,add_zero]; exact h,by unfold weight; omega,by simp⟩
  have pair : ∃ w, (w = f.i ∨ w = f.j) ∧ 2 ≤ C w := by
    unfold joint off at *
    by_cases h : 2 ≤ C f.i
    · exact ⟨_,Or.inl rfl,h⟩
    exact ⟨_,Or.inr rfl,by omega⟩
  obtain ⟨w,hw,large⟩ := pair
  have away : w ≠ t := by rcases hw with rfl|rfl; exact f.it; exact f.jt
  have h := (f.donor C (by omega) w away large).layer G i
  rw [layer_add,layer_pile,layer_pile] at h
  have step : (H □ G).Adj (w,i) (w,j) := boxProd_adj_right.mpr edge
  have a := h.trans ((Produces.of_le le_rfl).add (Produces.move step))
  refine ⟨_,pile w 1,by rw [layer_pile]; exact a,?_,?_⟩
  · unfold weight
    rw [f.delta w away]
    omega
  intro D
  rcases hw with rfl|rfl
  · simp [joint,pile,f.ia.ne.symm,f.ib.symm]
  simp [joint,pile,f.aj,f.jb.ne.symm]

variable [Fintype V]
theorem joint_sweep (S : Finset V) (ok : supported G S) (D : V → Config I) :
    ∃ Q : Config V, Produces (H □ G) (∑ x ∈ S, layer x (D x)) (pack t Q) ∧
      (∑ x ∈ S, f.weight (D x)) ≤ 4*(∑ x, Q x)+3*S.card+∑ x ∈ S, f.joint (D x) := by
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
      ← add_sum_erase S (fun x => f.joint (D x)) hi]
    rcases choice with one|two
    · obtain ⟨k,R,give,bound,same⟩ := f.joint_donate (D i) edge
      obtain ⟨Q,go,cost⟩ := ih _ (erase_ssubset hi) one (Function.update D j (D j+R))
      rw [update_sum _ hji D R (fun _ => f.weight) (f.weight_add _ _),
          show (∑ x ∈ S.erase i, f.joint (Function.update D j (D j+R) x)) =
            ∑ x ∈ S.erase i, f.joint (D x) from sum_congr rfl (fun x _ => by
              by_cases e : x = j
              · simp [e,same]
              simp [e])] at cost
      rw [update_sum _ hji D R layer (layer_add _ _ _)] at go
      have send := give.add (Produces.of_le (G := H □ G)
        (le_refl (∑ x ∈ S.erase i, layer x (D x))))
      rw [add_assoc,add_comm (layer j R)] at send
      refine ⟨pile i k+Q,?_,?_⟩
      · rw [pack_add,pack_one]
        exact send.trans ((Produces.of_le le_rfl).add go)
      simp only [Pi.add_apply,sum_add_distrib,show (∑ x, pile i k x) = k by simp [pile]]
      omega
    obtain ⟨k,l,bound,pay⟩ := f.joint_route (D i) (D j) edge
    obtain ⟨Q,go,cost⟩ := ih _ ((erase_ssubset hji).trans (erase_ssubset hi)) two D
    rw [← add_sum_erase _ _ hji,← add_sum_erase _ (fun x => f.weight (D x)) hji,
      ← add_sum_erase _ (fun x => f.joint (D x)) hji,← add_assoc]
    refine ⟨pile i k+pile j l+Q,?_,?_⟩
    · rw [pack_add,pack_add,pack_one,pack_one]
      exact pay.add go
    have sc' := card_erase_add_one hji
    simp only [Pi.add_apply,sum_add_distrib,show (∑ x, pile i k x) = k by simp [pile],
      show (∑ x, pile j l x) = l by simp [pile]]
    omega

end Pebbling.Row.Frame
#print axioms Pebbling.Row.Frame.joint_sweep
