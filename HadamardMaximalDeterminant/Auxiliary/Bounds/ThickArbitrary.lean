import Init

namespace Hadamard.ThickArbitrary

-- The largest diagonal occurs at one of the two extreme body sizes.
def scale (n : Nat) := 5*(20+3*n)
def diag (n w : Nat) := 6*scale n - w*(20+3*n-3*w)
def top (n k : Nat) := max (diag n 6) (diag n (6+n-k))

-- Lower bound on 1 + the spectral loss, as a ratio.
def factor (n k : Nat) : Nat × Nat :=
  if k = 3 ∧ n ≤ 4 then (13,10)
  else if k = 3 ∧ n = 5 then (19,16)
  else (1,1)

def passes (n k : Nat) : Bool :=
  let (a,b) := factor n k
  decide (5^(n-1)*(20+3*n)*top n k^(23-n)*b <
    662671875^2*scale n^(23-n)*a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table :
    ((List.range 21).all fun n => (List.range 12).all fun k =>
      !(decide (3 ≤ k ∧ k ≤ n ∧ n+k ≤ 23)) || passes n k) = true := by
  decide +kernel

theorem exclude (n k value : Nat) (hk : 3 ≤ k) (hb : k ≤ n) (hm : n+k ≤ 23)
    (bound : value * (scale n^(23-n)*(factor n k).1) ≤
      5^(n-1)*(20+3*n)*top n k^(23-n)*(factor n k).2) :
    value < 662671875^2 := by
  have row := List.all_eq_true.mp table n (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row k (List.mem_range.mpr (by omega))
  simp only [show (3 ≤ k ∧ k ≤ n ∧ n+k ≤ 23) = True from
    propext (iff_true_intro ⟨hk,hb,hm⟩), decide_true, Bool.not_true,
    Bool.false_or, passes, decide_eq_true_eq] at cell
  rw [Nat.mul_assoc (662671875^2)] at cell
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bound cell)

-- Ordered pairs, with distance floors in hundredths and norm floor t/4.
def energy (n same i j t : Nat) : Prop :=
  t^2*10000*top n 3^2 ≤
    16*scale n^2*(same*i^2+((23-n)*(22-n)-same)*j^2)

theorem exceptional :
    energy 3 114 45 25 4 ∧ energy 4 102 47 21 4 ∧ energy 5 96 41 16 3 := by
  unfold energy
  decide +kernel

-- Cross multiplication for the increasing function 3x²/(6+4x).
theorem loss_mono (x t : Nat) (h : t ≤ x) :
    3*t^2*(6+4*x) ≤ 3*x^2*(6+4*t) := by
  have a := Nat.mul_le_mul_left (18*(x+t)+12*x*t) h
  grind

end Hadamard.ThickArbitrary
