import Init

open Std Lean.Grind
namespace Goodman.MomentGap

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Weighted sum of an observable on (node, mass) pairs. -/
def moment (f : R → R) : List (R × R) → R
  | [] => 0
  | (x,w) :: xs => w * f x + moment f xs

/-- A lower bound on the quadratic on the support transfers to the determinant.
Taking the zero function allows any empty open interval (a,b). -/
theorem gap (xs : List (R × R)) (a b : R) (c : R → R)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hs : ∀ z ∈ xs, c z.1 ≤ (z.1-a)*(z.1-b)) :
    let m := moment (fun _ => 1) xs
    let s := moment id xs
    let t := moment (fun x => x*x) xs
    (s-a*m)*(b*m-s) + m*moment c xs ≤ m*t-s*s := by
  have aux : 0 ≤ moment (fun _ => 1) xs ∧
      0 ≤ moment (fun x => x*x) xs - (a+b)*moment id xs +
        a*b*moment (fun _ => 1) xs - moment c xs := by
    induction xs with
    | nil => simp [moment]; grind
    | cons z xs ih =>
      obtain ⟨x,w⟩ := z
      simp only [List.forall_mem_cons] at hw hs
      obtain ⟨hm, hq⟩ := ih hw.2 hs.2
      have h : 0 ≤ w*((x-a)*(x-b)-c x) :=
        OrderedRing.mul_nonneg hw.1 (by have := hs.1; grind)
      simp only [moment, id_eq]
      have := hw.1
      constructor <;> grind
  have := OrderedRing.mul_nonneg aux.1 aux.2
  grind

/-- Adjusting each weight by N-x preserves the determinant in this form. -/
theorem adjusted_gap (xs : List (R × R)) (a b N : R)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hs : ∀ z ∈ xs, z.1 ≤ a ∨ b ≤ z.1) (hab : a ≤ b) :
    let m := moment (fun _ => 1) xs
    let s := moment id xs
    (s-a*m)*(b*m-s) ≤
      s*moment (fun x => N-x) xs - m*moment (fun x => x*(N-x)) xs := by
  have transfer (ys : List (R × R)) :
      moment (fun _ => 0) ys = 0 ∧
      moment (fun x => N-x) ys = N*moment (fun _ => 1) ys - moment id ys ∧
      moment (fun x => x*(N-x)) ys = N*moment id ys - moment (fun x => x*x) ys := by
    induction ys with
    | nil => simp [moment]; grind
    | cons z ys ih =>
      obtain ⟨x,w⟩ := z
      simp only [moment, id_eq]
      grind
  have bound := gap xs a b (fun _ => 0) hw (by
    intro z hz
    rcases hs z hz with h | h
    · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
    · exact OrderedRing.mul_nonneg (by grind) (by grind))
  obtain ⟨h0,h1,h2⟩ := transfer xs
  dsimp only at bound ⊢
  rw [h0] at bound
  rw [h1,h2]
  grind

end Goodman.MomentGap
