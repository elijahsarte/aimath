import OverfullConjecture.ToggleBalance

namespace ToggleThreshold

def budget (C w b : Int) : Int :=
  max ((C-1)*(w+b)-4*C+2) ((C+1)*b-2*C+C*C-max 0 (3*C-w))

/-- Only the pure lower bounds, full general row and one mixed shore
    row are needed. Split the sorted inside list before its last C terms. -/
theorem necessary (rest top : List Int) (C w b Y J : Int)
    (size : (rest.length : Int) = w-C)
    (rank : (top.length : Int) = C)
    (ord : ∀ x ∈ rest, ∀ y ∈ top, x ≤ y)
    (inside : (w-2)*C+w ≤ rest.sum + top.sum)
    (outside : (b-2)*C+b ≤ Y)
    (full : rest.sum + top.sum + Y ≤ 2*(w+b)+J-2)
    (mixed : top.sum + Y ≤ J-(C-1)*C+C*C) :
    budget C w b ≤ J := by
  have h := (ToggleBalance.compress rest top C (rest.sum + top.sum - w*C) ord
    (by rw [size, rank]; grind)).2
  unfold ToggleBalance.high at h
  rw [rank] at h
  unfold budget
  grind

/-- Put 2C copies of C in each block and fill with C+1.
    x and y count selected copies of C. -/
theorem sufficient (C w b J a d x y : Int) (hc : 2 ≤ C)
    (enough : budget C w b ≤ J)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xa : x ≤ a) (yd : y ≤ d)
    (xu : x ≤ 2*C) (yu : y ≤ 2*C)
    (aw : a-x ≤ w-2*C) (db : d-y ≤ b-2*C) :
    let D := (C+1)*(a+d)-x-y
    (a+d-2)*C+a+d-2*a*d ≤ D ∧
    D ≤ 2*(a+d)+J-2 ∧ D ≤ J-(a-1)*C+a*a := by
  have cross : x+y ≤ 2*C+2*(a*d) := by
    by_cases h : a = 0
    · simp [h]; omega
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ a) (by omega : 0 ≤ d)
    omega
  have gap : 0 ≤ (a-C)*(a-C-1) := by
    by_cases h : a ≤ C
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by omega)
  have gap' : 0 ≤ (a-C)*(a-C+1) := by
    by_cases h : a < C
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by omega)
  have gen := Int.mul_nonneg (by omega : 0 ≤ C-2) (by omega : 0 ≤ w+b-a-d)
  have out := Int.mul_nonneg (by omega : 0 ≤ C) (by omega : 0 ≤ b-d)
  unfold budget at enough
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> grind

end ToggleThreshold
#print axioms ToggleThreshold.necessary
#print axioms ToggleThreshold.sufficient


namespace ToggleThreshold

/-- Exact test for the proposed two-level assignment. Each admissible
    quadruple is a subset type, including its two low-entry counts. -/
def passes (C w b J : Int) : Prop :=
  ∀ a d x y : Int, 4 ≤ a+d →
    0 ≤ x → 0 ≤ y → x ≤ a → y ≤ d → x ≤ 2*C → y ≤ 2*C →
    a-x ≤ w-2*C → d-y ≤ b-2*C →
    let D := (C+1)*(a+d)-x-y
    (a+d-2)*C+a+d-2*a*d ≤ D ∧
    D ≤ 2*(a+d)+J-2 ∧ D ≤ J-(a-1)*C+a*a

theorem sharp (C w b J : Int) (hc : 2 ≤ C) (hw : 2*C ≤ w) (hb : 2*C ≤ b) :
    passes C w b J ↔ budget C w b ≤ J := by
  constructor
  · intro h
    have full := (h w b (2*C) (2*C) (by omega) (by omega) (by omega)
      hw hb (Int.le_refl _) (Int.le_refl _) (Int.le_refl _) (Int.le_refl _)).2.1
    have mixed := (h C b (max 0 (3*C-w)) (2*C) (by omega) (by omega)
      (by omega) (by omega) hb (by omega) (Int.le_refl _) (by omega) (Int.le_refl _)).2.2
    unfold budget
    grind
  · intro h a d x y _
    exact sufficient C w b J a d x y hc h

end ToggleThreshold
#print axioms ToggleThreshold.sharp

namespace ToggleThreshold

/-- Minimum deficit from the constant C+1 on k selected entries. -/
def loss (C n k : Int) := max 0 (max (min 0 (2*C-n)+k) (2*C-2*n+2*k))

def extendedBudget (C w b : Int) :=
  max ((C-1)*(w+b)-4*C+2) ((C+1)*b-2*C+C*C-loss C w C)

theorem agrees (C w b : Int) (hw : 2*C ≤ w) :
    extendedBudget C w b = budget C w b := by
  unfold extendedBudget budget loss
  omega

theorem lowerBudget (rest top : List Int) (C w b Y J : Int)
    (size : (rest.length : Int) = w-C)
    (rank : (top.length : Int) = C)
    (ord : ∀ x ∈ rest, ∀ y ∈ top, x ≤ y)
    (inside : (w-2)*C+w ≤ rest.sum + top.sum)
    (outside : (b-2)*C+b ≤ Y)
    (full : rest.sum + top.sum + Y ≤ 2*(w+b)+J-2)
    (mixed : top.sum + Y ≤ J-(C-1)*C+C*C) :
    extendedBudget C w b ≤ J := by
  have bound (q : Int) := (ToggleBalance.compress rest top q
    (rest.sum + top.sum - w*q) ord (by rw [size, rank]; grind)).2
  have h := bound C
  have h' := bound (C-1)
  unfold ToggleBalance.high at h h'
  rw [rank] at h h'
  unfold extendedBudget loss
  grind

/-- Deficits of selected entries in a balanced block. -/
def allowed (C n k x : Int) : Prop :=
  0 ≤ k ∧ k ≤ n ∧ loss C n k ≤ x ∧ x ≤ 2*k ∧ x ≤ 2*C ∧ x ≤ k+max 0 (2*C-n)

private theorem omitted (C n k x : Int) (hc : 2 ≤ C) (hn : 4 ≤ n)
    (h : allowed C n k x) : 2*C-x ≤ (C-1)*(n-k) := by
  unfold allowed loss at h
  by_cases e : C = 2
  · grind
  have := Int.mul_nonneg (by omega : 0 ≤ C-3) (by omega : 0 ≤ n-k)
  grind

private theorem peak (C w a x : Int) (h : allowed C w a x) :
    (2*C+1)*a-a*a-x ≤ C*C+C-loss C w C := by
  have p : 0 ≤ (a-C)*(a-C-1) := by
    by_cases e : a ≤ C
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by omega)
  have q : 0 ≤ (a-C)*(a-C+1) := by
    by_cases e : a < C
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by omega)

  unfold allowed at h
  unfold loss at h ⊢
  grind

def balancedPasses (C w b J : Int) : Prop :=
  ∀ a d x y : Int, 4 ≤ a+d → allowed C w a x → allowed C b d y →
    let D := (C+1)*(a+d)-x-y
    (a+d-2)*C+a+d-2*a*d ≤ D ∧
    D ≤ 2*(a+d)+J-2 ∧ D ≤ J-(a-1)*C+a*a

theorem extendedSharp (C w b J : Int) (hc : 2 ≤ C)
    (hw : C ≤ w) (hb : C ≤ b) (fw : 4 ≤ w) (fb : 4 ≤ b) :
    balancedPasses C w b J ↔ extendedBudget C w b ≤ J := by
  constructor
  · intro h
    have allW : allowed C w w (2*C) := by unfold allowed loss; omega
    have allB : allowed C b b (2*C) := by unfold allowed loss; omega
    have top : allowed C w C (loss C w C) := by unfold allowed loss; omega
    have full := (h w b (2*C) (2*C) (by omega) allW allB).2.1
    have mixed := (h C b (loss C w C) (2*C) (by omega) top allB).2.2
    unfold extendedBudget
    grind
  · intro h a d x y _ i o
    have u := omitted C w a x hc fw i
    have v := omitted C b d y hc fb o
    have t := peak C w a x i
    have cross : x+y ≤ 2*C+2*(a*d) := by
      unfold allowed at i o
      by_cases e : a = 0
      · simp [e]; omega
      have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ a) o.1
      grind
    have db := o.2.1
    unfold extendedBudget at h
    dsimp
    refine ⟨?_, ?_, ?_⟩ <;> grind

end ToggleThreshold
#print axioms ToggleThreshold.lowerBudget
#print axioms ToggleThreshold.extendedSharp

namespace ToggleThreshold

/-- Choose z entries of the larger deficit and k-z of the smaller one. -/
def selectDeficits (n base count k x : Int) : Prop :=
  ∃ z : Int, 0 ≤ z ∧ z ≤ count ∧ 0 ≤ k-z ∧ k-z ≤ n-count ∧ x = base*k+z

theorem realizes (C n k x : Int) (hn : C ≤ n) :
    allowed C n k x ↔
      if 2*C ≤ n then selectDeficits n 0 (2*C) k x
      else selectDeficits n 1 (2*C-n) k x := by
  unfold allowed loss selectDeficits
  by_cases e : 2*C ≤ n
  · simp only [e, ↓reduceIte]
    constructor
    · intro h
      exact ⟨x, by simp; omega⟩
    · rintro ⟨z, h₁, h₂, h₃, h₄, hz⟩
      simp at hz
      grind
  · simp only [e, ↓reduceIte]
    constructor
    · intro h
      exact ⟨x-k, by simp; omega⟩
    · rintro ⟨z, h₁, h₂, h₃, h₄, hz⟩
      simp at hz
      grind

end ToggleThreshold
#print axioms ToggleThreshold.realizes
