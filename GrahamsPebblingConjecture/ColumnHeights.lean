import Dyadic

/-! A column inequality stable under Cartesian products. The distance
argument is explicit, so only additivity on products is used. -/

namespace Pebbling
open Finset

def heightCost {V : Type*} [Fintype V] (h l : V → ℕ) := ∑ v, (h v - l v)

def heightDemand (d : ℕ) := 2^d - 1

def ColumnBound {V : Type*} [Fintype V] (E : V → V → Prop) (dist : V → V → ℕ) :=
  ∀ (h l : V → ℕ), (∃ z, h z = 0) →
    (∀ v, l v ≤ h v) → (∀ v, h v ≤ l v + 1) →
    (∀ u v, E u v → l u ≤ h v) →
    ∀ (r : V) (d : ℕ), heightDemand d ≤
      heightCost h l + ∑ v, heightDemand (d - dist r v - h v)

variable {V W : Type*} [Fintype V] [Fintype W]

theorem column_product {E : V → V → Prop} {F : W → W → Prop}
    {a : V → V → ℕ} {b : W → W → ℕ}
    (first : ColumnBound E a) (second : ColumnBound F b) :
    ColumnBound (fun p q : V × W =>
      (E p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ F p.2 q.2))
      (fun p q => a p.1 q.1 + b p.2 q.2) := by
  classical
  intro h l zero le step cross r d
  obtain ⟨⟨x, y⟩, hxy⟩ := zero
  have exist (f : V × W → ℕ) (w : W) :=
    exists_min_image univ (fun v => f (v,w)) ⟨x, mem_univ _⟩
  choose u _ hu using exist h
  choose z _ hz using exist l
  let m w := h (u w,w)
  let n w := l (z w,w)
  have hm (v : V) (w : W) : m w ≤ h (v,w) := hu w v (mem_univ _)
  have hn (v : V) (w : W) : n w ≤ l (v,w) := hz w v (mem_univ _)
  have mn (w : W) : n w ≤ m w := (hn (u w) w).trans (le _)
  have ms (w : W) : m w ≤ n w + 1 := (hm (z w) w).trans (step _)
  have mc (i j : W) (e : F i j) : n i ≤ m j :=
    (hn (u j) i).trans (cross (u j,i) (u j,j) (.inr ⟨rfl,e⟩))
  have top := second m n ⟨y, Nat.eq_zero_of_le_zero ((hm x y).trans hxy.le)⟩ mn ms mc r.2 d
  have one (w : W) : m w - n w + heightDemand (d - b r.2 w - m w) ≤
      (∑ v, (h (v,w) - l (v,w))) +
      ∑ v, heightDemand (d - (a r.1 v + b r.2 w) - h (v,w)) := by
    let H v := h (v,w) - m w
    let L v := l (v,w) - m w
    have lo (v : V) : L v ≤ H v := Nat.sub_le_sub_right (le _) _
    have st (v : V) : H v ≤ L v + 1 := by
      have := step (v,w)
      unfold H L
      omega
    have cr (i j : V) (e : E i j) : L i ≤ H j :=
      Nat.sub_le_sub_right (cross (i,w) (j,w) (.inl ⟨e,rfl⟩)) _
    have base := first H L ⟨u w, Nat.sub_self _⟩ lo st cr r.1 (d - b r.2 w - m w)
    have change (v : V) : d - b r.2 w - m w - a r.1 v - H v =
        d - (a r.1 v + b r.2 w) - h (v,w) := by
      have := hm v w
      unfold H
      omega
    simp only [change] at base
    have extra := single_le_sum (f := fun v => m w - l (v,w))
      (fun _ _ => Nat.zero_le _) (mem_univ (z w))
    have pay : m w - n w + heightCost H L ≤ ∑ v, (h (v,w) - l (v,w)) := by
      apply (Nat.add_le_add_right extra (heightCost H L)).trans
      unfold heightCost
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      unfold H L
      have := hm v w
      omega
    omega
  have all := sum_le_sum (s := univ) (fun w _ => one w)
  rw [sum_add_distrib, sum_add_distrib] at all
  apply top.trans
  unfold heightCost
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, sum_comm (f := fun v w =>
    heightDemand (d - (a r.1 v + b r.2 w) - h (v,w)))]
  exact all


open SimpleGraph

theorem sufficient_height_cost [DecidableEq V] {G : SimpleGraph V}
    (connected : G.Connected) {e : ℕ} (base : Sufficient G (Fintype.card V + e))
    (h l : V → ℕ) (zero : ∃ z, h z = 0) (le : ∀ v, l v ≤ h v)
    (step : ∀ v, h v ≤ l v + 1) (cross : ∀ i j, G.Adj i j → l i ≤ h j)
    (r : V) : heightDemand (h r) ≤ heightCost h l + e := by
  obtain ⟨z, hz⟩ := zero
  by_cases pos : 0 < h r
  case neg => simp [heightDemand, Nat.eq_zero_of_not_pos pos]
  have exists_drop : ∃ v, h r ≤ h v ∧ l v < h v := by
    by_contra! flat
    have propagate {u v : V} (p : G.Walk u v) : h r ≤ h u → h r ≤ h v := by
      induction p with
      | nil => exact id
      | @cons x y _ edge _ ih =>
        intro high
        exact ih (high.trans ((flat x high).trans (cross x y edge)))
    obtain ⟨p, _⟩ := connected.exists_isPath r z
    have := propagate p le_rfl
    omega
  obtain ⟨v, high, drop⟩ := exists_drop
  let peaks := univ.filter fun i => l i = h i
  have marked : z ∈ peaks := mem_filter.mpr ⟨mem_univ _, by have := le z; omega⟩
  have outside : v ∉ peaks := fun a => drop.ne (mem_filter.mp a).2
  have lower := terminal_piles_lower_bound (G := G) h peaks marked outside hz (pos.trans_le high)
    (fun {x y} edge => (step y).trans (Nat.add_le_add_right (cross y x edge.symm) _))
    (fun {x y} edge hy => (mem_filter.mp hy).2.ge.trans (cross y x edge.symm)) _ base
  have tally : peaks.card + heightCost h l = Fintype.card V := by
    have eq (x : V) : (if l x = h x then 1 else 0) + (h x - l x) = 1 := by
      have := step x
      have := le x
      split <;> omega
    have all := sum_congr (s₁ := univ) rfl (fun x _ => eq x)
    rw [sum_add_distrib, ← sum_filter] at all
    simpa [peaks, heightCost] using all
  have mono : 2^h r ≤ (2:ℕ)^h v := Nat.pow_le_pow_right (by decide) high
  unfold heightDemand
  omega

theorem partner_height_cost [DecidableEq V] {G : SimpleGraph V} {F : SimpleGraph W}
    (connected : G.Connected) {e : ℕ} (base : Sufficient G (Fintype.card V + e))
    {b : W → W → ℕ} (paths : ∀ t w, ∃ p : F.Walk w t, p.length ≤ b t w)
    (second : ColumnBound F.Adj b)
    (h l : V × W → ℕ) (zero : ∃ z, h z = 0) (le : ∀ v, l v ≤ h v)
    (step : ∀ v, h v ≤ l v + 1)
    (cross : ∀ i j, (G □ F).Adj i j → l i ≤ h j) (r : V × W) :
    heightDemand (h r) ≤ heightCost h l + Fintype.card W * e := by
  classical
  obtain ⟨⟨x, y⟩, hxy⟩ := zero
  have exist (f : V × W → ℕ) (w : W) :=
    exists_min_image univ (fun v => f (v,w)) ⟨x, mem_univ _⟩
  choose u _ hu using exist h
  choose z _ hz using exist l
  let m w := h (u w,w)
  let n w := l (z w,w)
  have hm (v : V) (w : W) : m w ≤ h (v,w) := hu w v (mem_univ _)
  have hn (v : V) (w : W) : n w ≤ l (v,w) := hz w v (mem_univ _)
  have mn (w : W) : n w ≤ m w := (hn (u w) w).trans (le _)
  have ms (w : W) : m w ≤ n w + 1 := (hm (z w) w).trans (step _)
  have mc (i j : W) (e : F.Adj i j) : n i ≤ m j :=
    (hn (u j) i).trans (cross _ _ (boxProd_adj_right.mpr e))
  let d := h r
  have top := second m n ⟨y, Nat.eq_zero_of_le_zero ((hm x y).trans hxy.le)⟩ mn ms mc r.2 d
  have one (w : W) : m w - n w + heightDemand (d - b r.2 w - m w) ≤
      (∑ v, (h (v,w) - l (v,w))) +
      e := by
    let H v := h (v,w) - m w
    let L v := l (v,w) - m w
    have lo (v : V) : L v ≤ H v := Nat.sub_le_sub_right (le _) _
    have st (v : V) : H v ≤ L v + 1 := by
      have := step (v,w)
      unfold H L
      omega
    have cr (i j : V) (e : G.Adj i j) : L i ≤ H j :=
      Nat.sub_le_sub_right (cross (i,w) (j,w) (boxProd_adj_left.mpr e)) _
    have baseCost := sufficient_height_cost connected base H L ⟨u w, Nat.sub_self _⟩ lo st cr r.1
    have rise {i j : W} (p : F.Walk i j) : h (r.1,j) ≤ h (r.1,i) + p.length := by
      induction p with
      | nil => simp
      | @cons i j k edge p ih =>
        have one := cross (r.1,j) (r.1,i) (boxProd_adj_right.mpr edge.symm)
        have two := step (r.1,j)
        rw [Walk.length_cons]
        omega
    obtain ⟨p, len⟩ := paths r.2 w
    have high : d ≤ h (r.1,w) + p.length := rise p
    have mono : heightDemand (d - b r.2 w - m w) ≤ heightDemand (H r.1) := by
      unfold heightDemand
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
        (show d - b r.2 w - m w ≤ H r.1 by unfold H; omega)) _
    have extra := single_le_sum (f := fun v => m w - l (v,w))
      (fun _ _ => Nat.zero_le _) (mem_univ (z w))
    have pay : m w - n w + heightCost H L ≤ ∑ v, (h (v,w) - l (v,w)) := by
      apply (Nat.add_le_add_right extra (heightCost H L)).trans
      unfold heightCost
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      unfold H L
      have := hm v w
      omega
    omega
  have all := sum_le_sum (s := univ) (fun w _ => one w)
  rw [sum_add_distrib, sum_add_distrib] at all
  apply top.trans
  unfold heightCost
  rw [Fintype.sum_prod_type, sum_comm]
  rw [sum_const, card_univ] at all
  exact all

theorem sharp_active_bound [DecidableEq V] (h low C : V → ℕ) (r : V) (empty : C r = 0)
    (hle : ∀ v, low v ≤ h v)
    (gap : (∑ v, 2^h v * (2 * ((C v + 1) / 2))) <
      2^h r + ∑ v, 2^low v * (2 * (C v % 2))) :
    (∑ v, C v) + (univ.filter fun v => low v < h v ∨ v = r).card + (if h r = 0 then 0 else 1) <
      Fintype.card V + 2^h r := by
  have point (v : V) :
      C v + (if low v < h v ∨ v = r then 1 else 0) + 2^low v * (2 * (C v % 2)) ≤
      1 + 2^h v * (2 * ((C v + 1) / 2)) := by
    have pos : 0 < (2:ℕ)^h v := Nat.pow_pos (by decide)
    have base := Nat.mul_le_mul_right (2 * (C v / 2)) pos
    rw [Nat.one_mul] at base
    rw [show 2 * ((C v + 1) / 2) = 2 * (C v / 2) + 2 * (C v % 2) by omega,
      Nat.mul_add]
    split
    next alt =>
      rcases alt with lt | e
      case inr => subst v; simp [empty]
      have twice : 2^(low v + 1) ≤ (2:ℕ)^h v := Nat.pow_le_pow_right (by decide) lt
      rw [pow_succ] at twice
      rcases show C v % 2 = 0 ∨ C v % 2 = 1 by omega with e | e <;>
        rw [e] <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
    next ge =>
      rw [show low v = h v by have := hle v; omega]
      omega
  have total := sum_le_sum (s := univ) (fun v _ => point v)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter] at total
  simp at total
  split
  · omega
  · rename_i pos
    have even (f g : V → ℕ) : ∃ n, (∑ v, f v * (2 * g v)) = n * 2 := by
      refine ⟨∑ v, f v * g v, ?_⟩
      rw [Finset.sum_mul]
      exact sum_congr rfl fun v _ => by rw [Nat.mul_assoc, Nat.mul_comm 2]
    obtain ⟨a, ha⟩ := even (fun v => 2^h v) (fun v => (C v + 1) / 2)
    obtain ⟨b, hb⟩ := even (fun v => 2^low v) (fun v => C v % 2)
    have hr : (2:ℕ)^h r = 2^(h r - 1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h r)]
    omega

theorem no_gap_of_sharp_cuts [DecidableEq V] {K p : ℕ} (E : V → V → Prop) (r : V)
    (cuts : ∀ h low : V → ℕ, (∃ z, h z = 0) →
      (∀ v, low v ≤ h v) → (∀ v, h v ≤ low v + 1) →
      (∀ u v, E u v → low u ≤ h v) →
      Fintype.card V + 2^h r ≤ p + (univ.filter fun v => low v < h v ∨ v = r).card +
        (if h r = 0 then 0 else 1))
    (x y C : V → ℕ) (pos : ∀ v, 0 < x v) (le : ∀ v, x v ≤ y v)
    (bound : ∀ v, y v ≤ 2^K) (twice : ∀ v, y v ≤ 2*x v)
    (edge : ∀ u v, E u v → x u ≤ y v) (mass : p ≤ ∑ v, C v) (empty : C r = 0) :
    y r + (∑ v, x v * (2 * (C v % 2))) ≤
      ∑ v, y v * (2 * ((C v + 1) / 2)) := by
  by_contra! gap
  obtain ⟨j, _, good⟩ := dyadic_gap x y (fun v => 2 * (C v % 2))
    (fun v => 2 * ((C v + 1) / 2)) r pos le bound gap
  let H v := dyadicHeight (2^K) j (y v)
  let L v := dyadicHeight (2^K) j (x v)
  have pn : 0 < (2:ℕ)^K := Nat.pow_pos (by decide)
  obtain ⟨z, _, hz⟩ := exists_min_image univ H ⟨r, mem_univ _⟩
  let m := H z
  let h v := H v - m
  let l v := L v - m
  have hl (v : V) : l v ≤ h v :=
    Nat.sub_le_sub_right (dyadic_mono pn j (le v)) _
  have step (v : V) : h v ≤ l v + 1 := by
    have a : H v ≤ L v + 1 := dyadic_lip pn j _ _ (twice v)
    unfold h l
    omega
  have cross (u v : V) (e : E u v) : l u ≤ h v :=
    Nat.sub_le_sub_right (dyadic_mono pn j (edge u v e)) _
  have cap := cuts h l ⟨z, Nat.sub_self _⟩ hl step cross
  have eq (v : V) : 2^m * 2^h v = (2:ℕ)^H v := by
    rw [← pow_add, Nat.add_sub_of_le (hz v (mem_univ _))]
  have more (v : V) : (2:ℕ)^L v ≤ 2^m * 2^l v := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (show L v ≤ m + l v by unfold l; omega)
  have normalized : (∑ v, 2^h v * (2 * ((C v + 1) / 2))) <
      2^h r + ∑ v, 2^l v * (2 * (C v % 2)) := by
    apply (Nat.mul_lt_mul_left (show 0 < (2:ℕ)^m from Nat.pow_pos (by decide))).mp
    rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum, eq]
    have rewriteH (v : V) (b : ℕ) : 2^m * (2^h v * b) = 2^H v * b := by
      rw [← Nat.mul_assoc, eq]
    simp only [rewriteH]
    refine lt_of_lt_of_le good (Nat.add_le_add_left ?_ _)
    apply sum_le_sum
    intro v _
    rw [← Nat.mul_assoc (2^m) (2^l v)]
    exact Nat.mul_le_mul_right _ (more v)
  have a := sharp_active_bound h l C r empty hl normalized
  omega

/-- Under the finite height-cut inequalities every placement of the
specified size passes the parity potential test, even with odd coefficients
chosen separately at every vertex. -/
theorem parity_of_sharp_cuts [DecidableEq V] {p : ℕ} (G : SimpleGraph V) (r : V)
    (cuts : ∀ h low : V → ℕ, (∃ z, h z = 0) →
      (∀ v, low v ≤ h v) → (∀ v, h v ≤ low v + 1) →
      (∀ u v, G.Adj u v → low u ≤ h v) →
      Fintype.card V + 2^h r ≤ p + (univ.filter fun v => low v < h v ∨ v = r).card +
        (if h r = 0 then 0 else 1))
    (w odd C : V → ℕ) (positive : ∀ v, 0 < w v) (small : ∀ v, odd v ≤ w v)
    (edge : ∀ {x y}, G.Adj x y → 2 * w y ≤ 2 * w x + odd y)
    (mass : p ≤ ∑ v, C v) (empty : C r = 0) :
    odd r ≤ parityPotential w odd C := by
  let x v := w v - odd v / 2
  let k := ∑ v, w v
  have high : (∑ v, w v) + 1 < 2^(k+1) := Nat.lt_two_pow_self
  have bound (v : V) : w v ≤ 2^(k+1) :=
    (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
      (by omega)
  have good := no_gap_of_sharp_cuts G.Adj r cuts x w C
    (fun v => by unfold x; have := positive v; have := small v; omega)
    (fun v => Nat.sub_le _ _) bound
    (fun v => by unfold x; have := small v; omega)
    (fun u v e => by unfold x; have := edge e.symm; omega) mass empty
  have point (v : V) :
      w v * (2 * ((C v + 1) / 2)) ≤
      2 * w v * (C v / 2) + odd v * (C v % 2) + x v * (2 * (C v % 2)) := by
    rw [show 2 * ((C v + 1) / 2) = 2 * (C v / 2) + 2 * (C v % 2) by omega,
      Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (w v) 2]
    unfold x
    rcases show C v % 2 = 0 ∨ C v % 2 = 1 by omega with e | e <;>
      rw [e] <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
  have total := good.trans (sum_le_sum (fun v _ => point v))
  rw [sum_add_distrib] at total
  exact (small r).trans (Nat.le_of_add_le_add_right total)

/-- Every positive integer parity test passes at the product threshold
when the second factor has the column bound. -/
theorem partner_parity [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {F : SimpleGraph W}
    (connected : G.Connected) {e : ℕ} (base : Sufficient G (Fintype.card V + e))
    {b : W → W → ℕ} (paths : ∀ t w, ∃ p : F.Walk w t, p.length ≤ b t w)
    (second : ColumnBound F.Adj b) (r : V × W)
    (w odd C : V × W → ℕ) (positive : ∀ v, 0 < w v) (small : ∀ v, odd v ≤ w v)
    (edge : ∀ {x y}, (G □ F).Adj x y → 2 * w y ≤ 2 * w x + odd y)
    (mass : (Fintype.card V + e) * Fintype.card W ≤ ∑ v, C v) (empty : C r = 0) :
    odd r ≤ parityPotential w odd C := by
  refine parity_of_sharp_cuts (G □ F) r ?_ w odd C positive small edge mass empty
  intro h l zero le step cross
  have pay := partner_height_cost connected base paths second h l zero le step cross r
  have tally : heightCost h l ≤ (univ.filter fun v => l v < h v ∨ v = r).card := by
    have each (v : V × W) : h v - l v ≤ if l v < h v ∨ v = r then 1 else 0 := by
      have := step v
      split <;> omega
    have total := sum_le_sum (s := univ) (fun v _ => each v)
    rw [← sum_filter] at total
    simpa [heightCost] using total
  have one : 1 ≤ (univ.filter fun v => l v < h v ∨ v = r).card :=
    card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩
  rw [Fintype.card_prod, Nat.add_mul, Nat.mul_comm e]
  unfold heightDemand at pay
  split
  · rename_i hr
    rw [hr, Nat.pow_zero]
    omega
  · omega

end Pebbling
