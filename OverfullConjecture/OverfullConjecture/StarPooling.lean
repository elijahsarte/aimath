module
public import OverfullConjecture.StarSegments

@[expose] public section
namespace OverfullConjecture.Quota.Star.CliquePlan

private def Rate (p : Nat) (f : Nat → Nat) :=
  ∃ u q : Nat, 0 < q ∧ q ≤ p+1 ∧ ∀ j, f j = u*j/q

private theorem compareRate {u q v d : Nat} (hq : 0 < q) (hd : 0 < d)
    (h : u*d ≤ v*q) (j : Nat) : u*j/q ≤ v*j/d := by
  rw [Nat.le_div_iff_mul_le hd]
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = (u*j/q*q)*d := by ac_rfl
    _ ≤ u*j*d := Nat.mul_le_mul_right d (Nat.div_mul_le_self _ _)
    _ = u*d*j := by ac_rfl
    _ ≤ v*q*j := Nat.mul_le_mul_right j h
    _ = _ := by ac_rfl

private theorem Rate.meet {p : Nat} {f g : Nat → Nat} (hf : Rate p f) (hg : Rate p g) :
    Rate p (fun j => min (f j) (g j)) := by
  obtain ⟨u,q,hq,bq,F⟩ := hf
  obtain ⟨v,d,hd,bd,G⟩ := hg
  rcases Nat.le_total (u*d) (v*q) with h | h
  · refine ⟨u,q,hq,bq,fun j => ?_⟩
    dsimp only
    rw [F, G, Nat.min_eq_left (compareRate hq hd h j)]
  · refine ⟨v,d,hd,bd,fun j => ?_⟩
    dsimp only
    rw [F, G, Nat.min_eq_right (compareRate hd hq h j)]

/-- One supporting line works simultaneously at every pooling factor. -/
theorem pooling_bounded (k n m s : Nat) :
    ∃ u q : Nat, 0 < q ∧ q ≤ min (peak n (2^(k+1))) (2^(k+1)*2)+1 ∧
      ∀ j, capacity k n (m*j) (s*j) = u*j/q := by
  let r := 2^(k+1)
  let p := peak n r
  have seg (a : Nat) : Rate (min p (r*2)) (fun j => segment p r (m*j) (s*j) a) := by
    let g := gain p r a
    let t := gain p r (a+1) - g
    have ht : t ≤ p := Nat.le_trans (Nat.sub_le _ _) (by simp [gain, Nat.min_le_left])
    have slope : t ≤ r*2 := by
      unfold t g gain
      cases a with
      | zero => simp [Nat.min_le_right]
      | succ a =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.mul_succ]
        have : 0 ≤ r := Nat.zero_le _
        omega
    refine ⟨(g-t*a)*m+t*s,t+1,by omega,by omega,fun j => ?_⟩
    simp only [segment, t, g, Nat.add_mul, Nat.mul_assoc]
  have base : Rate (min p (r*2)) (fun j => min (s*j) (p*(m*j))) :=
    Rate.meet (f := fun j => s*j) (g := fun j => p*(m*j))
      ⟨s,1,by omega,by omega,by simp⟩ ⟨p*m,1,by omega,by omega,by simp [Nat.mul_assoc]⟩
  simp only [capacity_short]
  exact base.meet ((seg 0).meet ((seg (min 1 p)).meet (seg (p/r-1))))

theorem pooling (k n m s : Nat) :
    ∃ u q : Nat, 0 < q ∧ q ≤ peak n (2^(k+1))+1 ∧
      ∀ j, capacity k n (m*j) (s*j) = u*j/q := by
  obtain ⟨u,q,hq,bq,H⟩ := pooling_bounded k n m s
  exact ⟨u,q,hq,by omega,H⟩

theorem pooling_period (k n m s : Nat) :
    ∃ q : Nat, 0 < q ∧ q ≤ peak n (2^(k+1))+1 ∧
      ∀ j, capacity k n (m*(j+q)) (s*(j+q)) =
        capacity k n (m*j) (s*j) + capacity k n (m*q) (s*q) := by
  obtain ⟨u,q,hq,bq,H⟩ := pooling k n m s
  refine ⟨q,hq,bq,fun j => ?_⟩
  rw [H, H, H, Nat.mul_add, Nat.add_mul_div_right _ _ hq, Nat.mul_div_cancel _ hq]

/-- Pooling two batches on the same ray gains at most one unit. -/
theorem pooling_carry (k n m s i j : Nat) :
    let C := fun a => capacity k n (m*a) (s*a)
    C (i+j) = C i + C j ∨ C (i+j) = C i + C j + 1 := by
  obtain ⟨u,q,hq,_,H⟩ := pooling k n m s
  dsimp only
  rw [H, H, H, Nat.mul_add]
  have bound (a : Nat) := Nat.mod_lt a hq
  have h := Nat.mod_add_div (u*i) q
  have g := Nat.mod_add_div (u*j) q
  have e := Nat.mod_add_div (u*i+u*j) q
  have bi := bound (u*i)
  have bj := bound (u*j)
  have bc := bound (u*i+u*j)
  have lo : u*i/q + u*j/q ≤ (u*i+u*j)/q := by
    rw [Nat.le_div_iff_mul_le hq, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have hi : q*((u*i+u*j)/q) < q*(u*i/q + u*j/q + 2) := by
    simp only [Nat.mul_add, Nat.mul_two]
    omega
  have := Nat.lt_of_mul_lt_mul_left hi
  omega

end OverfullConjecture.Quota.Star.CliquePlan

namespace OverfullConjecture.Quota.Star
open CliquePlan in
theorem Ranked.pooling_iff {I : Type} [DecidableEq I] {pool : List I}
    {ms : List (List I)} (k m d : Nat) (nd : pool.Nodup)
    (lo : 2 ≤ pool.length) (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    ∃ u q : Nat, 0 < q ∧ q ≤ pool.length ∧ ∀ j b,
      (∃ rows : List ((I → Bool) × Nat), rows.length ≤ m*j ∧
        (rows.map Prod.snd).sum = b ∧
        (∀ x ∈ rows, Ranked pool ms (k+1) x.1 x.2) ∧
        ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ d*j) ↔ b*q ≤ u*j := by
  obtain ⟨u,q,hq,bq,H⟩ := pooling k pool.length m (pool.length*d)
  unfold peak at bq
  refine ⟨u,q,hq,by omega,fun j b => ?_⟩
  rw [Ranked.clique_plan_iff k _ _ b nd lo rob pairs, capacity_iff,
    ← Nat.mul_assoc, H, Nat.le_div_iff_mul_le hq]

end OverfullConjecture.Quota.Star
