import Init

namespace Hadamard.CliqueCover

def scale (n : Nat) := 5*(20+3*n)
def diagonal (n : Nat) := 6*scale n - 11*(n+3)
def cap (n : Nat) := if n = 3 then 66 else if n = 4 then 84 else 102
def normTenths (n : Nat) := if n = 3 then 10 else if n = 4 then 8 else 5

-- Scaled shift for two missing sets of sizes a,b with intersection c.
def shift (n a b c : Nat) :=
  scale n + (20+3*n)*c - 3*(5+a)*(5+b)

theorem diagonal_floor (n a : Nat) (ha : 1 ≤ a) (hb : a+2 ≤ n) :
    11*(n+3) ≤ shift n a a a := by
  have h := Nat.mul_le_mul_right (3*a+4) hb
  unfold shift scale
  grind

set_option maxRecDepth 4096 in
theorem local_bounds (n a b c : Nat) (lo : 3 ≤ n) (hi : n ≤ 5)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ua : a+2 ≤ n) (ub : b+2 ≤ n)
    (ca : c ≤ a) (cb : c ≤ b) (hu : a+b ≤ n+c) :
    3*(5+a)*(5+b) ≤ scale n + (20+3*n)*c ∧ shift n a b c ≤ cap n := by
  have tab : ∀ i : Fin 3, ∀ j k l : Fin 4,
      let x := 3+i.val
      1 ≤ j.val → 1 ≤ k.val → j.val+2 ≤ x → k.val+2 ≤ x →
      l.val ≤ j.val → l.val ≤ k.val → j.val+k.val ≤ x+l.val →
      3*(5+j.val)*(5+k.val) ≤ scale x + (20+3*x)*l.val ∧
      shift x j.val k.val l.val ≤ cap x := by decide +kernel
  have h := tab ⟨n-3,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  exact h ha hb ua ub ca cb hu

-- Both possible outside adjacency bits give this absolute entry floor.
theorem distance (s u r : Nat) (hr : r ≤ u) (_hu : u ≤ s) :
    min u (s-u) * r ≤ u * min r (s-r) := by
  by_cases h : r ≤ s-r
  · rw [Nat.min_eq_left h]
    exact Nat.mul_le_mul_right r (Nat.min_le_left _ _)
  · rw [Nat.min_eq_right (by omega : s-r ≤ r), Nat.mul_comm u]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.min_le_right _ _) (by omega)) hr

-- H is total missing incidence. I counts ordered intersections including loops.
def lower (n : Nat) := if n = 3 then 17346 else if n = 4 then 14649 else 13068

def checkSum (n h : Nat) : Bool :=
  let m := 23-n
  decide (h ≤ m*(n-2) →
    n*(lower n + m*cap n + 3*(5*m+h)^2) ≤
      n*(scale n*m^2) + (20+3*n)*h^2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem sum_floor (n h i : Nat) (lo : 3 ≤ n) (hi : n ≤ 5)
    (hh : h ≤ (23-n)*(n-2)) (cs : h^2 ≤ n*i) :
    lower n + (23-n)*cap n + 3*(5*(23-n)+h)^2 ≤
      scale n*(23-n)^2 + (20+3*n)*i := by
  have tab : ∀ x : Fin 3, ∀ y : Fin 55, checkSum (3+x.val) y.val = true := by
    decide +kernel
  have small : h < 55 := by
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;> omega
  have row := tab ⟨n-3,by omega⟩ ⟨h,small⟩
  simp only [Nat.add_sub_of_le lo, checkSum, decide_eq_true_eq] at row
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  rw [Nat.mul_add n (scale n * _), Nat.mul_left_comm n (20+3*n)]
  exact Nat.le_trans (row hh) (Nat.add_le_add_left (Nat.mul_le_mul_left _ cs) _)

def num (n : Nat) := if n ≤ 5 then 60+4*normTenths n else 1
def den (n : Nat) := if n ≤ 5 then 10*num n else 1
def gain (n : Nat) := if n ≤ 5 then den n + 3*normTenths n^2 else 1

theorem energy (n : Nat) (lo : 3 ≤ n) (hi : n ≤ 5) :
    (normTenths n * diagonal n * cap n)^2 * ((23-n)*(22-n)) ≤
      (10 * min (cap n) (scale n - cap n) * lower n)^2 := by
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;> decide

theorem exclude (n value : Nat) (lo : 3 ≤ n) (hi : n ≤ 23)
    (bound : value * (scale n^(23-n)*gain n) ≤
      5^(n-1)*(20+3*n)*diagonal n^(23-n)*den n) :
    value < 662671875^2 := by
  have tab : ∀ i : Fin 21, let x := 3+i.val
    5^(x-1)*(20+3*x)*diagonal x^(23-x)*den x <
      662671875^2 * (scale x^(23-x)*gain x) := by decide +kernel
  have row := tab ⟨n-3,by omega⟩
  simp only [Nat.add_sub_of_le lo] at row
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bound row)

end Hadamard.CliqueCover
