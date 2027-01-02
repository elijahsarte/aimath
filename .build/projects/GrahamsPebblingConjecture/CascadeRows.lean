import CascadeDelete

namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

omit [DecidableEq V] [DecidableEq I] in
theorem weight_add (C D : Config I) : f.weight (C+D) = f.weight C + f.weight D := by
  simp only [weight,f.off_add,Pi.add_apply]
  omega

omit [DecidableEq V] [DecidableEq I] in
theorem near_add (C D : Config I) : f.near (C+D) = f.near C + f.near D := by
  simp only [near,Pi.add_apply]
  omega

omit [DecidableEq I] in
theorem update_sum {M : Type*} [AddCommMonoid M] (S : Finset V) {j : V} (hj : j ∈ S)
    (D : V → Config I) (R : Config I) (g : V → Config I → M)
    (add : g j (D j+R) = g j (D j)+g j R) :
    (∑ x ∈ S, g x (Function.update D j (D j+R) x)) = (∑ x ∈ S, g x (D x))+g j R := by
  rw [← add_sum_erase S _ hj,← add_sum_erase S (fun x => g x (D x)) hj,
    Function.update_self,add,add_right_comm]
  congr 1
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [Function.update_of_ne (mem_erase.mp hx).1]

variable [Fintype V]

def pack (t : I) (D : Config V) := ∑ x, pile (t,x) (D x)

theorem pack_add (t : I) (C D : Config V) : pack t (C+D) = pack t C + pack t D := by
  unfold pack
  simp only [Pi.add_apply,← RootTree.join_pile,sum_add_distrib]

theorem pack_one (t : I) (i : V) (n : ℕ) : pack t (pile i n) = pile (t,i) n := by
  unfold pack
  rw [sum_eq_single i]
  · simp [pile]
  · intro x _ h
    ext z
    simp [pile,h]
  simp

theorem sweep (S : Finset V) (ok : supported G S) (D : V → Config I) :
    ∃ Q : Config V, Produces (H □ G) (∑ x ∈ S, layer x (D x)) (pack t Q) ∧
      2*(∑ x ∈ S, f.weight (D x)) ≤ 8*(∑ x, Q x)+6*S.card+∑ x ∈ S, f.near (D x) := by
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
      ← add_sum_erase S (fun x => f.near (D x)) hi]
    rcases choice with one|two
    · obtain ⟨k,R,give,bound⟩ := f.donate (D i) edge
      obtain ⟨Q,go,cost⟩ := ih _ (erase_ssubset hi) one (Function.update D j (D j+R))
      rw [update_sum _ hji D R (fun _ => f.weight) (f.weight_add _ _),
          update_sum _ hji D R (fun _ => f.near) (f.near_add _ _)] at cost
      rw [update_sum _ hji D R layer (layer_add _ _ _)] at go
      have send := give.add (Produces.of_le (G := H □ G)
        (le_refl (∑ x ∈ S.erase i, layer x (D x))))
      rw [add_assoc,add_comm (layer j R)] at send
      refine ⟨pile i k+Q,?_,?_⟩
      · rw [pack_add,pack_one]
        exact send.trans ((Produces.of_le le_rfl).add go)
      simp only [Pi.add_apply,sum_add_distrib,show (∑ x, pile i k x) = k by simp [pile]]
      omega
    obtain ⟨k,l,bound,pay⟩ := f.pair_route (D i) (D j) edge
    obtain ⟨Q,go,cost⟩ := ih _ ((erase_ssubset hji).trans (erase_ssubset hi)) two D
    rw [← add_sum_erase _ _ hji,← add_sum_erase _ (fun x => f.weight (D x)) hji,
      ← add_sum_erase _ (fun x => f.near (D x)) hji,← add_assoc]
    refine ⟨pile i k+pile j l+Q,?_,?_⟩
    · rw [pack_add,pack_add,pack_one,pack_one]
      exact pay.add go
    have sc' := card_erase_add_one hji
    simp only [Pi.add_apply,sum_add_distrib,show (∑ x, pile i k x) = k by simp [pile],
      show (∑ x, pile j l x) = l by simp [pile]]
    omega

end Pebbling.Row.Frame
#print axioms Pebbling.Row.Frame.sweep
