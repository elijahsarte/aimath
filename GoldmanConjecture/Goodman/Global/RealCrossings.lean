module

public import Goodman.Global.PowerValenceExact

open Set
@[expose] public section
noncomputable section

namespace Goodman

/-- Strict crossing of a real level supplies an interior point, regardless of direction. -/
theorem strict_level_crossing {g : ℝ → ℝ} {a b w : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b))
    (hcross : (g a < w ∧ w < g b) ∨ (g b < w ∧ w < g a)) :
    ∃ t ∈ Ioo a b, g t = w := by
  have he : w ∈ g '' Icc a b := by
    rcases hcross with h | h
    · exact intermediate_value_Icc hab.le hg ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' hab.le hg ⟨h.1.le,h.2.le⟩
  obtain ⟨t,ht,hw⟩ := he
  have ha : a < t := by
    by_contra hn
    have hta : t = a := le_antisymm (le_of_not_gt hn) ht.1
    subst t
    rcases hcross with h | h <;> linarith only [h.1,h.2,hw]
  have hb : t < b := by
    by_contra hn
    have htb : t = b := le_antisymm ht.2 (le_of_not_gt hn)
    subst t
    rcases hcross with h | h <;> linarith only [h.1,h.2,hw]
  exact ⟨t,⟨ha,hb⟩,hw⟩

/-- Disjoint strict crossings along an injective curve whose image lies in
    the disk and whose f-values lie on the real axis force a valence budget.
    No polynomial degree bound or exterior-zero hypothesis is required. -/
theorem real_crossing_valence_budget (f : ℂ → ℂ) (p k : ℕ) (hv : AtMostValent p f)
    (φ : ℝ → ℂ) (hφ : Function.Injective φ) (g : ℝ → ℝ) (hg : Continuous g)
    (a b : Fin k → ℝ) (w : ℝ) (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i ≤ a j)
    (hinside : ∀ i t, t ∈ Icc (a i) (b i) → φ t ∈ disk)
    (hreal : ∀ i t, t ∈ Icc (a i) (b i) → f (φ t) = (g t : ℂ))
    (hcross : ∀ i, (g (a i) < w ∧ w < g (b i)) ∨ (g (b i) < w ∧ w < g (a i))) : k ≤ p := by
  have hx (i : Fin k) : ∃ t ∈ Ioo (a i) (b i), g t = w :=
    strict_level_crossing (hab i) hg.continuousOn (hcross i)
  choose t ht hw using hx
  have hmem (i : Fin k) : t i ∈ Icc (a i) (b i) := ⟨(ht i).1.le,(ht i).2.le⟩
  have hinj : Function.Injective (fun i => φ (t i)) := by
    intro i j he
    have he' := hφ he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · have hs := hsep i j hij
      have hi := (ht i).2
      have hj := (ht j).1
      linarith only [he',hs,hi,hj]
    · have hs := hsep j i hji
      have hi := (ht j).2
      have hj := (ht i).1
      linarith only [he',hs,hi,hj]
  have hh := valence_tuple_card_le hv (fun i => φ (t i)) hinj
    (fun i => hinside i (t i) (hmem i)) (w : ℂ) (fun i => by rw [hreal i (t i) (hmem i),hw i])
  simpa using hh

/-- A concrete obstruction to the zero-fiber-only approach: this sextic has
    two interior zeros and four boundary zeros, but three disjoint real
    level crossings rule out bivalence. -/
theorem aligned_sextic_not_bivalent :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-1/4)*(1+z)^4) := by
  intro hv
  let g : ℝ → ℝ := fun x => x*(x-1/4)*(1+x)^4
  let a : Fin 3 → ℝ := ![-3/4,-1/2,0]
  let b : Fin 3 → ℝ := ![-1/2,0,1/2]
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hφ : Function.Injective (fun x : ℝ => (x : ℂ)) := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact congrArg Complex.re h
  have hab : ∀ i, a i < b i := by
    intro i
    fin_cases i <;> norm_num [a,b]
  have hsep : ∀ i j, i < j → b i ≤ a j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [a,b] at h <;> norm_num [a,b]
  have hinside : ∀ i x, x ∈ Icc (a i) (b i) → (x : ℂ) ∈ disk := by
    intro i x hx
    change ‖(x : ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have ha := hx.1
    have hb := hx.2
    fin_cases i <;> norm_num [a,b] at ha hb <;> constructor <;> linarith only [ha,hb]
  have hreal : ∀ i x, x ∈ Icc (a i) (b i) →
      (x : ℂ)*((x : ℂ)-1/4)*(1+(x : ℂ))^4 = (g x : ℂ) := by
    intro i x _
    dsimp only [g]
    push_cast; ring
  have hcross : ∀ i, (g (a i) < 1/256 ∧ 1/256 < g (b i)) ∨ (g (b i) < 1/256 ∧ 1/256 < g (a i)) := by
    intro i
    fin_cases i <;> norm_num [a,b,g]
  have hh := real_crossing_valence_budget _ 2 3 hv _ hφ g hg a b (1/256) hab hsep hinside hreal hcross
  omega

/-- An entire real interval of aligned sextics has three disjoint crossings. -/
theorem aligned_sextic_family_not_bivalent (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/4) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+z)^4) := by
  intro hv
  let g : ℝ → ℝ := fun x => x*(x-u)*(1+x)^4
  let a : Fin 3 → ℝ := ![-3/4,-1/2,0]
  let b : Fin 3 → ℝ := ![-1/2,0,1/2]
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hφ : Function.Injective (fun x : ℝ => (x : ℂ)) := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact congrArg Complex.re h
  have hab : ∀ i, a i < b i := by
    intro i
    fin_cases i <;> norm_num [a,b]
  have hsep : ∀ i j, i < j → b i ≤ a j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [a,b] at h <;> norm_num [a,b]
  have hinside : ∀ i x, x ∈ Icc (a i) (b i) → (x : ℂ) ∈ disk := by
    intro i x hx
    change ‖(x : ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have ha := hx.1
    have hb := hx.2
    fin_cases i <;> norm_num [a,b] at ha hb <;> constructor <;> linarith only [ha,hb]
  have hreal : ∀ i x, x ∈ Icc (a i) (b i) →
      (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+(x : ℂ))^4 = (g x : ℂ) := by
    intro i x _
    dsimp only [g]
    push_cast; ring
  have hcross : ∀ i, (g (a i) < 1/256 ∧ 1/256 < g (b i)) ∨ (g (b i) < 1/256 ∧ 1/256 < g (a i)) := by
    intro i
    fin_cases i <;> norm_num [a,b,g] <;>
      (first | linarith only [hu0,hu1] | (left; constructor <;> linarith only [hu0,hu1]))
  have hh := real_crossing_valence_budget _ 2 3 hv _ hφ g hg a b (1/256) hab hsep hinside hreal hcross
  omega

/-- A perturbation on the real diameter need only preserve the four endpoint
    inequalities, not the polynomial form or its zero fiber. The margin is
    uniform throughout the sextic fourth-row localization interval. -/
theorem aligned_sextic_perturbation_not_bivalent (f : ℂ → ℂ) (g : ℝ → ℝ)
    (hg : Continuous g) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (hreal : ∀ x : ℝ, f (x : ℂ) = (g x : ℂ))
    (ha : |g (-3/4) - (-3/4)*(-3/4-u)*(1+(-3/4))^4| < 1/2048)
    (hb : |g (-1/2) - (-1/2)*(-1/2-u)*(1+(-1/2))^4| < 1/2048)
    (hc : |g 0| < 1/2048)
    (hd : |g (1/2) - (1/2)*(1/2-u)*(1+1/2)^4| < 1/2048) :
    ¬ AtMostValent 2 f := by
  intro hv
  have hA : g (-3/4) < 1/256 := by
    have h := (abs_lt.mp ha).2
    norm_num at h
    linarith only [h,hu1]
  have hB : (1/256 : ℝ) < g (-1/2) := by
    have h := (abs_lt.mp hb).1
    norm_num at h
    linarith only [h,hu0]
  have hC : g 0 < 1/256 := by
    have h := (abs_lt.mp hc).2
    linarith only [h]
  have hD : (1/256 : ℝ) < g (1/2) := by
    have h := (abs_lt.mp hd).1
    norm_num at h
    linarith only [h,hu1]
  let a : Fin 3 → ℝ := ![-3/4,-1/2,0]
  let b : Fin 3 → ℝ := ![-1/2,0,1/2]
  have hφ : Function.Injective (fun x : ℝ => (x : ℂ)) := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact congrArg Complex.re h
  have hab : ∀ i, a i < b i := by
    intro i
    fin_cases i <;> norm_num [a,b]
  have hsep : ∀ i j, i < j → b i ≤ a j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [a,b] at h <;> norm_num [a,b]
  have hinside : ∀ i x, x ∈ Icc (a i) (b i) → (x : ℂ) ∈ disk := by
    intro i x hx
    change ‖(x : ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have hleft := hx.1
    have hright := hx.2
    fin_cases i <;> norm_num [a,b] at hleft hright <;> constructor <;> linarith only [hleft,hright]
  have hcross : ∀ i, (g (a i) < 1/256 ∧ 1/256 < g (b i)) ∨ (g (b i) < 1/256 ∧ 1/256 < g (a i)) := by
    intro i
    fin_cases i
    · exact Or.inl ⟨hA,hB⟩
    · exact Or.inr ⟨hC,hB⟩
    · exact Or.inl ⟨hC,hD⟩
  have hh := real_crossing_valence_budget f 2 3 hv _ hφ g hg a b (1/256) hab hsep hinside
    (fun _ x _ => hreal x) hcross
  omega

/-- The aligned family is excluded throughout the possible fourth-row radius. -/
theorem aligned_sextic_full_radius_not_bivalent (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+z)^4) := by
  let g : ℝ → ℝ := fun x => x*(x-u)*(1+x)^4
  have hg : Continuous g := by dsimp [g]; fun_prop
  apply aligned_sextic_perturbation_not_bivalent _ g hg u hu0 hu1
  · intro x
    dsimp only [g]
    push_cast; ring
  · change |g (-3/4) - g (-3/4)| < 1/2048
    rw [sub_self,abs_zero]
    norm_num
  · change |g (-1/2) - g (-1/2)| < 1/2048
    rw [sub_self,abs_zero]
    norm_num
  · norm_num [g]
  · change |g (1/2) - g (1/2)| < 1/2048
    rw [sub_self,abs_zero]
    norm_num

/-- The endpoints of a crossing interval may lie on the boundary: only the strict crossing point must be inside. -/
theorem real_open_crossing_valence_budget (f : ℂ → ℂ) (p k : ℕ) (hv : AtMostValent p f)
    (φ : ℝ → ℂ) (hφ : Function.Injective φ) (g : ℝ → ℝ) (hg : Continuous g)
    (a b : Fin k → ℝ) (w : ℝ) (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i ≤ a j)
    (hinside : ∀ i t, t ∈ Ioo (a i) (b i) → φ t ∈ disk)
    (hreal : ∀ i t, t ∈ Icc (a i) (b i) → f (φ t) = (g t : ℂ))
    (hcross : ∀ i, (g (a i) < w ∧ w < g (b i)) ∨ (g (b i) < w ∧ w < g (a i))) : k ≤ p := by
  have hx (i : Fin k) : ∃ t ∈ Ioo (a i) (b i), g t = w :=
    strict_level_crossing (hab i) hg.continuousOn (hcross i)
  choose t ht hw using hx
  have hmem (i : Fin k) : t i ∈ Icc (a i) (b i) := ⟨(ht i).1.le,(ht i).2.le⟩
  have hinj : Function.Injective (fun i => φ (t i)) := by
    intro i j he
    have he' := hφ he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · have hs := hsep i j hij
      have hi := (ht i).2
      have hj := (ht j).1
      linarith only [he',hs,hi,hj]
    · have hs := hsep j i hji
      have hi := (ht j).2
      have hj := (ht i).1
      linarith only [he',hs,hi,hj]
  have hh := valence_tuple_card_le hv (fun i => φ (t i)) hinj
    (fun i => hinside i (t i) (ht i)) (w : ℂ) (fun i => by rw [hreal i (t i) (hmem i),hw i])
  simpa using hh

/-- Two positive humps separated by a zero and preceded by a boundary zero force three disk preimages. -/
theorem real_boundary_bump_not_bivalent (f : ℂ → ℂ) (g : ℝ → ℝ)
    (hg : Continuous g) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hreal : ∀ x : ℝ, f (x : ℂ) = (g x : ℂ))
    (ha : g (-1) = 0) (hb : 0 < g (-1/2)) (hc : g 0 = 0) (hd : 0 < g t) :
    ¬ AtMostValent 2 f := by
  intro hv
  let w : ℝ := min (g (-1/2)) (g t) / 2
  have hm : 0 < min (g (-1/2)) (g t) := lt_min hb hd
  have hw0 : 0 < w := by dsimp only [w]; linarith only [hm]
  have hwb : w < g (-1/2) := by
    have hh := min_le_left (g (-1/2)) (g t)
    dsimp only [w]
    linarith only [hh,hm]
  have hwd : w < g t := by
    have hh := min_le_right (g (-1/2)) (g t)
    dsimp only [w]
    linarith only [hh,hm]
  have hwa : g (-1) < w := by rw [ha]; exact hw0
  have hwc : g 0 < w := by rw [hc]; exact hw0
  let a : Fin 3 → ℝ := ![-1,-1/2,0]
  let b : Fin 3 → ℝ := ![-1/2,0,t]
  have hφ : Function.Injective (fun x : ℝ => (x : ℂ)) := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact congrArg Complex.re h
  have hab : ∀ i, a i < b i := by
    intro i
    fin_cases i
    · norm_num [a,b]
    · norm_num [a,b]
    · exact ht0
  have hsep : ∀ i j, i < j → b i ≤ a j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [a,b] at h <;> norm_num [a,b]
  have hinside : ∀ i x, x ∈ Ioo (a i) (b i) → (x : ℂ) ∈ disk := by
    intro i x hx
    change ‖(x : ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have hl := hx.1
    have hr := hx.2
    fin_cases i <;> norm_num [a,b] at hl hr <;> constructor <;> linarith only [hl,hr,ht1]
  have hcross : ∀ i, (g (a i) < w ∧ w < g (b i)) ∨ (g (b i) < w ∧ w < g (a i)) := by
    intro i
    fin_cases i
    · exact Or.inl ⟨hwa,hwb⟩
    · exact Or.inr ⟨hwc,hwb⟩
    · exact Or.inl ⟨hwc,hwd⟩
  have hh := real_open_crossing_valence_budget f 2 3 hv _ hφ g hg a b w hab hsep hinside
    (fun _ x _ => hreal x) hcross
  omega

/-- An arbitrary continuous real factor with a boundary zero and two positive evaluations suffices. -/
theorem real_boundary_factor_not_bivalent (f : ℂ → ℂ) (q : ℝ → ℝ) (hq : Continuous q)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hreal : ∀ x : ℝ, f (x : ℂ) = ((x*(x-u)*q x : ℝ) : ℂ))
    (ha : q (-1) = 0) (hb : 0 < q (-1/2)) (hc : 0 < q ((1+u)/2)) :
    ¬ AtMostValent 2 f := by
  let g : ℝ → ℝ := fun x => x*(x-u)*q x
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have ht0 : 0 < (1+u)/2 := by linarith only [hu0]
  have ht1 : (1+u)/2 < 1 := by linarith only [hu1]
  apply real_boundary_bump_not_bivalent f g hg ((1+u)/2) ht0 ht1 hreal
  · dsimp only [g]
    rw [ha,mul_zero]
  · dsimp only [g]
    apply mul_pos _ hb
    nlinarith only [hu0]
  · simp [g]
  · dsimp only [g]
    exact mul_pos (mul_pos ht0 (by linarith only [hu1])) hc

/-- Every aligned power with an actual boundary zero is excluded for the full interior radius. -/
theorem aligned_power_full_unit_radius_not_bivalent (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (m : ℕ) (hm : 0 < m) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+z)^m) := by
  let q : ℝ → ℝ := fun x => (1+x)^m
  have hq : Continuous q := by dsimp only [q]; fun_prop
  apply real_boundary_factor_not_bivalent _ q hq u hu0 hu1
  · intro x
    dsimp only [q]
    push_cast; ring
  · norm_num [q,zero_pow (Nat.ne_of_gt hm)]
  · dsimp only [q]
    exact pow_pos (by norm_num) _
  · dsimp only [q]
    exact pow_pos (by linarith only [hu0]) _

/-- Strictly separated alternating samples on an open diameter force three preimages. -/
theorem real_alternating_samples_not_bivalent (f : ℂ → ℂ) (g : ℝ → ℝ) (hg : Continuous g)
    (hreal : ∀ x : ℝ, f (x : ℂ) = (g x : ℂ)) (w : ℝ)
    (ha : g (-1) < w) (hb : w < g (-1/2)) (hc : g 0 < w) (hd : w < g (1/2)) :
    ¬ AtMostValent 2 f := by
  intro hv
  let a : Fin 3 → ℝ := ![-1,-1/2,0]
  let b : Fin 3 → ℝ := ![-1/2,0,1/2]
  have hφ : Function.Injective (fun x : ℝ => (x : ℂ)) := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact congrArg Complex.re h
  have hab : ∀ i, a i < b i := by
    intro i
    fin_cases i <;> norm_num [a,b]
  have hsep : ∀ i j, i < j → b i ≤ a j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [a,b] at h <;> norm_num [a,b]
  have hinside : ∀ i x, x ∈ Ioo (a i) (b i) → (x : ℂ) ∈ disk := by
    intro i x hx
    change ‖(x : ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have hl := hx.1
    have hr := hx.2
    fin_cases i <;> norm_num [a,b] at hl hr <;> constructor <;> linarith only [hl,hr]
  have hcross : ∀ i, (g (a i) < w ∧ w < g (b i)) ∨ (g (b i) < w ∧ w < g (a i)) := by
    intro i
    fin_cases i
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨hc,hb⟩
    · exact Or.inl ⟨hc,hd⟩
  have hh := real_open_crossing_valence_budget f 2 3 hv _ hφ g hg a b w hab hsep hinside
    (fun _ x _ => hreal x) hcross
  omega

/-- Arbitrary continuous real factors satisfying three sample inequalities force a triple fiber. -/
theorem real_quartic_factor_samples_not_bivalent (f : ℂ → ℂ) (q : ℝ → ℝ)
    (hq : Continuous q) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (hreal : ∀ x : ℝ, f (x : ℂ) = ((x*(x-u)*q x : ℝ) : ℂ))
    (ha : q (-1) ≤ 1/256) (hb : 1/16 ≤ q (-1/2)) (hc : 1 ≤ q (1/2)) :
    ¬ AtMostValent 2 f := by
  let g : ℝ → ℝ := fun x => x*(x-u)*q x
  have hg : Continuous g := by dsimp only [g]; fun_prop
  apply real_alternating_samples_not_bivalent f g hg hreal (1/128)
  · have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+u by linarith only [hu0])
    have h2 := mul_le_mul_of_nonneg_right (show 1+u ≤ (15/11 : ℝ) by linarith only [hu1]) (show 0 ≤ (1/256 : ℝ) by norm_num)
    dsimp only [g]
    nlinarith only [h1,h2]
  · have h := mul_le_mul (show (1/4 : ℝ) ≤ 1/2*(1/2+u) by linarith only [hu0]) hb
      (show 0 ≤ (1/16 : ℝ) by norm_num) (show 0 ≤ 1/2*(1/2+u) by linarith only [hu0])
    dsimp only [g]
    nlinarith only [h]
  · norm_num [g]
  · have h := mul_le_mul (show (3/44 : ℝ) ≤ 1/2*(1/2-u) by linarith only [hu1]) hc
      (show 0 ≤ (1 : ℝ) by norm_num) (show 0 ≤ 1/2*(1/2-u) by linarith only [hu1])
    dsimp only [g]
    nlinarith only [h]

/-- Quartic exterior factors may have their repeated root strictly outside the closed disk. -/
theorem aligned_exterior_sextic_not_bivalent (u c : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (hc0 : 3/4 ≤ c) (hc1 : c ≤ 1) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+(c : ℂ)*z)^4) := by
  let q : ℝ → ℝ := fun x => (1+c*x)^4
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+(c : ℂ)*(x : ℂ))^4 =
      ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  have ha : q (-1) ≤ 1/256 := by
    have h : (1-c)^4 ≤ (1/4 : ℝ)^4 :=
      pow_le_pow_left₀ (by linarith only [hc1]) (by linarith only [hc0]) 4
    calc
      q (-1) = (1-c)^4 := by dsimp only [q]; ring
      _ ≤ (1/4 : ℝ)^4 := h
      _ = 1/256 := by norm_num
  have hb : 1/16 ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/2)^4 := by norm_num
      _ ≤ (1-c/2)^4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hc1]) 4
      _ = q (-1/2) := by dsimp only [q]; ring
  have hd : 1 ≤ q (1/2) := by
    calc
      (1 : ℝ) = 1^4 := by norm_num
      _ ≤ (1+c/2)^4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hc0]) 4
      _ = q (1/2) := by dsimp only [q]; ring
  exact real_quartic_factor_samples_not_bivalent _ q hq u hu0 hu1 hreal ha hb hd

/-- Monotonicity of four nonnegative real factors. -/
theorem real_four_product_mono (a b c d A B C D : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) (hD : d ≤ D) :
    a*b*c*d ≤ A*B*C*D := by
  have hA0 := ha.trans hA
  have hB0 := hb.trans hB
  have hC0 := hc.trans hC
  have hAB := mul_le_mul hA hB hb hA0
  have hABC := mul_le_mul hAB hC hc (mul_nonneg hA0 hB0)
  exact mul_le_mul hABC hD hd (mul_nonneg (mul_nonneg hA0 hB0) hC0)

/-- Four independently placed negative real exterior zeros, not necessarily repeated. -/
theorem separated_exterior_sextic_not_bivalent (u c₁ c₂ c₃ c₄ : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (h₁ : 3/4 ≤ c₁ ∧ c₁ ≤ 1) (h₂ : 3/4 ≤ c₂ ∧ c₂ ≤ 1)
    (h₃ : 3/4 ≤ c₃ ∧ c₃ ≤ 1) (h₄ : 3/4 ≤ c₄ ∧ c₄ ≤ 1) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+(c₁ : ℂ)*z)*(1+(c₂ : ℂ)*z)*(1+(c₃ : ℂ)*z)*(1+(c₄ : ℂ)*z)) := by
  let q : ℝ → ℝ := fun x => (1+c₁*x)*(1+c₂*x)*(1+c₃*x)*(1+c₄*x)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  apply real_quartic_factor_samples_not_bivalent _ q hq u hu0 hu1
  · intro x
    dsimp only [q]
    push_cast; ring
  · have h := real_four_product_mono (1+c₁*(-1)) (1+c₂*(-1)) (1+c₃*(-1)) (1+c₄*(-1))
      (1/4) (1/4) (1/4) (1/4)
      (by linarith only [h₁.2]) (by linarith only [h₂.2]) (by linarith only [h₃.2]) (by linarith only [h₄.2])
      (by linarith only [h₁.1]) (by linarith only [h₂.1]) (by linarith only [h₃.1]) (by linarith only [h₄.1])
    dsimp only [q]
    nlinarith only [h]
  · have h := real_four_product_mono (1/2) (1/2) (1/2) (1/2)
      (1+c₁*(-1/2)) (1+c₂*(-1/2)) (1+c₃*(-1/2)) (1+c₄*(-1/2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h₁.2]) (by linarith only [h₂.2]) (by linarith only [h₃.2]) (by linarith only [h₄.2])
    dsimp only [q]
    nlinarith only [h]
  · have h := real_four_product_mono (1) (1) (1) (1)
      (1+c₁*(1/2)) (1+c₂*(1/2)) (1+c₃*(1/2)) (1+c₄*(1/2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h₁.1]) (by linarith only [h₂.1]) (by linarith only [h₃.1]) (by linarith only [h₄.1])
    dsimp only [q]
    nlinarith only [h]

/-- A conjugate-reciprocal quadratic factor has the required three sample bounds.
    The parameters satisfy a = Re c and b = |c|² for a conjugate pair. -/
theorem conjugate_quadratic_samples (a b : ℝ) (ha : 31/32 ≤ a) (ha1 : a ≤ 1)
    (hab : a^2 ≤ b) (hb1 : b ≤ 1) :
    (0 ≤ 1-2*a+b ∧ 1-2*a+b ≤ 1/16) ∧
      1/4 ≤ 1-a+b/4 ∧ 1 ≤ 1+a+b/4 := by
  have hsq := sq_nonneg (1-a)
  have hprod := mul_nonneg (show 0 ≤ 1-a by linarith only [ha1])
    (show 0 ≤ 3-a by linarith only [ha1])
  have hb0 : 0 ≤ b := (sq_nonneg a).trans hab
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · nlinarith only [hsq,hab]
  · linarith only [ha,hb1]
  · nlinarith only [hprod,hab]
  · linarith only [ha,hb0]

/-- Exclude sextics with two independent conjugate exterior pairs in a real sector. -/
theorem conjugate_pair_exterior_sextic_not_bivalent (u a b A B : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (ha : 31/32 ≤ a) (ha1 : a ≤ 1) (hab : a^2 ≤ b) (hb1 : b ≤ 1)
    (hA : 31/32 ≤ A) (hA1 : A ≤ 1) (hAB : A^2 ≤ B) (hB1 : B ≤ 1) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) := by
  let q : ℝ → ℝ := fun x => (1+2*a*x+b*x^2)*(1+2*A*x+B*x^2)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+2*(a : ℂ)*(x : ℂ)+(b : ℂ)*(x : ℂ)^2)*
      (1+2*(A : ℂ)*(x : ℂ)+(B : ℂ)*(x : ℂ)^2) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  obtain ⟨h1,h2,h3⟩ := conjugate_quadratic_samples a b ha ha1 hab hb1
  obtain ⟨H1,H2,H3⟩ := conjugate_quadratic_samples A B hA hA1 hAB hB1
  have hneg : q (-1) ≤ 1/256 := by
    calc
      q (-1) = (1-2*a+b)*(1-2*A+B) := by dsimp only [q]; ring
      _ ≤ (1/16 : ℝ)*(1/16) := mul_le_mul h1.2 H1.2 H1.1 (by norm_num)
      _ = 1/256 := by norm_num
  have hhalf : 1/16 ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/4)*(1/4) := by norm_num
      _ ≤ (1-a+b/4)*(1-A+B/4) := mul_le_mul h2 H2 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1/4).trans h2)
      _ = q (-1/2) := by dsimp only [q]; ring
  have hpos : 1 ≤ q (1/2) := by
    calc
      (1 : ℝ) = 1*1 := by norm_num
      _ ≤ (1+a+b/4)*(1+A+B/4) := mul_le_mul h3 H3 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans h3)
      _ = q (1/2) := by dsimp only [q]; ring
  exact real_quartic_factor_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hpos


/-- Adaptive level selection: both upper samples strictly exceed both lower samples. -/
theorem real_adaptive_samples_not_bivalent (f : ℂ → ℂ) (g : ℝ → ℝ)
    (hg : Continuous g) (hreal : ∀ x : ℝ, f (x : ℂ) = (g x : ℂ))
    (hab : g (-1) < g (-1/2)) (had : g (-1) < g (1/2))
    (hcb : g 0 < g (-1/2)) (hcd : g 0 < g (1/2)) : ¬ AtMostValent 2 f := by
  let l := max (g (-1)) (g 0)
  let h := min (g (-1/2)) (g (1/2))
  have hlb : l < g (-1/2) := max_lt_iff.mpr ⟨hab,hcb⟩
  have hld : l < g (1/2) := max_lt_iff.mpr ⟨had,hcd⟩
  have hlh : l < h := lt_min hlb hld
  let w := (l+h)/2
  have hlw : l < w := by dsimp only [w]; linarith only [hlh]
  have hwh : w < h := by dsimp only [w]; linarith only [hlh]
  exact real_alternating_samples_not_bivalent f g hg hreal w
    ((le_max_left _ _).trans_lt hlw) (hwh.trans_le (min_le_left _ _))
    ((le_max_right _ _).trans_lt hlw) (hwh.trans_le (min_le_right _ _))

/-- A relative sample estimate allows larger perturbations than a fixed crossing level. -/
theorem real_factor_ratio_samples_not_bivalent (f : ℂ → ℂ) (q : ℝ → ℝ)
    (hq : Continuous q) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (hreal : ∀ x : ℝ, f (x : ℂ) = ((x*(x-u)*q x : ℝ) : ℂ))
    (ha : q (-1) ≤ 1/64) (hb : 0 < q (-1/2))
    (hratio : q (-1) ≤ (4/25)*q (-1/2)) (hc : 1 ≤ q (1/2)) : ¬ AtMostValent 2 f := by
  let g : ℝ → ℝ := fun x => x*(x-u)*q x
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hneg : g (-1) ≤ (1+u)/64 := by
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+u by linarith only [hu0])
    dsimp only [g]
    nlinarith only [hh]
  have hhalf : 0 < g (-1/2) := by
    dsimp only [g]
    exact mul_pos (by nlinarith only [hu0]) hb
  have hpos : (3/44 : ℝ) ≤ g (1/2) := by
    have hh := mul_le_mul (show (3/44 : ℝ) ≤ 1/2*(1/2-u) by linarith only [hu1]) hc
      (show 0 ≤ (1 : ℝ) by norm_num) (show 0 ≤ 1/2*(1/2-u) by linarith only [hu1])
    dsimp only [g]
    nlinarith only [hh]
  have hleft : g (-1) < g (-1/2) := by
    have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 1+u by linarith only [hu0])
    have hd := mul_pos (show 0 < 1/2*(1/2+u)-(1+u)*(4/25) by linarith only [hu0]) hb
    dsimp only [g]
    nlinarith only [hh,hd]
  have hright : g (-1) < g (1/2) := by linarith only [hneg,hpos,hu1]
  have hz : g 0 = 0 := by norm_num [g]
  exact real_adaptive_samples_not_bivalent f g hg hreal hleft hright
    (by rw [hz]; exact hhalf) (by rw [hz]; linarith only [hpos])

/-- Wider conjugate sectors: compare the boundary sample directly with the negative hump. -/
theorem conjugate_quadratic_ratio_samples (a b : ℝ) (ha : 15/16 ≤ a) (ha1 : a ≤ 1)
    (hab : a^2 ≤ b) (hb1 : b ≤ 1) :
    (0 ≤ 1-2*a+b ∧ 1-2*a+b ≤ 1/8) ∧
      1/4 ≤ 1-a+b/4 ∧ 1 ≤ 1+a+b/4 ∧
      1-2*a+b ≤ (2/5)*(1-a+b/4) := by
  have hsq := sq_nonneg (1-a)
  have hprod := mul_nonneg (show 0 ≤ 1-a by linarith only [ha1])
    (show 0 ≤ 3-a by linarith only [ha1])
  have hb0 : 0 ≤ b := (sq_nonneg a).trans hab
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · nlinarith only [hsq,hab]
  · linarith only [ha,hb1]
  · nlinarith only [hprod,hab]
  · linarith only [ha,hb0]
  · linarith only [ha,hb1]

/-- Exclude two independent conjugate exterior pairs in the larger reciprocal sector. -/
theorem wider_conjugate_pair_exterior_sextic_not_bivalent (u a b A B : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (ha : 15/16 ≤ a) (ha1 : a ≤ 1) (hab : a^2 ≤ b) (hb1 : b ≤ 1)
    (hA : 15/16 ≤ A) (hA1 : A ≤ 1) (hAB : A^2 ≤ B) (hB1 : B ≤ 1) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) := by
  let q : ℝ → ℝ := fun x => (1+2*a*x+b*x^2)*(1+2*A*x+B*x^2)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+2*(a : ℂ)*(x : ℂ)+(b : ℂ)*(x : ℂ)^2)*
      (1+2*(A : ℂ)*(x : ℂ)+(B : ℂ)*(x : ℂ)^2) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  obtain ⟨h1,h2,h3,h4⟩ := conjugate_quadratic_ratio_samples a b ha ha1 hab hb1
  obtain ⟨H1,H2,H3,H4⟩ := conjugate_quadratic_ratio_samples A B hA hA1 hAB hB1
  have hneg : q (-1) ≤ 1/64 := by
    calc
      q (-1) = (1-2*a+b)*(1-2*A+B) := by dsimp only [q]; ring
      _ ≤ (1/8 : ℝ)*(1/8) := mul_le_mul h1.2 H1.2 H1.1 (by norm_num)
      _ = 1/64 := by norm_num
  have hhalf : 0 < q (-1/2) := by
    have hh := mul_pos (show 0 < 1-a+b/4 by linarith only [h2]) (show 0 < 1-A+B/4 by linarith only [H2])
    dsimp only [q]
    nlinarith only [hh]
  have hratio : q (-1) ≤ (4/25)*q (-1/2) := by
    have hh := mul_le_mul h4 H4 H1.1 (show 0 ≤ (2/5)*(1-a+b/4) by linarith only [h2])
    dsimp only [q]
    nlinarith only [hh]
  have hpos : 1 ≤ q (1/2) := by
    calc
      (1 : ℝ) = 1*1 := by norm_num
      _ ≤ (1+a+b/4)*(1+A+B/4) := mul_le_mul h3 H3 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans h3)
      _ = q (1/2) := by dsimp only [q]; ring
  exact real_factor_ratio_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hratio hpos

end Goodman
end
end
