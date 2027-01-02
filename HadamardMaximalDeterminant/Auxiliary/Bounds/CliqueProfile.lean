import Init

namespace Hadamard.CliqueProfile

def s (n : Nat) := 5*(20+3*n)
def r (n : Nat) := 5*(n+5)
def d (n : Nat) := 6*s n - r n

-- A vertex with k neighbors has scaled diagonal shift (5+n-k)(5+3k).
theorem diagonal (n k : Nat) (lo : 6 ≤ n) (hi : n ≤ 23) (hk : k < n) :
    r n ≤ (5+n-k)*(5+3*k) ∧
    (1 ≤ k → 8*(n+4) ≤ (5+n-k)*(5+3*k)) ∧
    (2 ≤ k → 11*(n+3) ≤ (5+n-k)*(5+3*k)) := by
  have tab : ∀ i : Fin 18, ∀ j : Fin 23, let x := 6+i.val
    let y := j.val
    y < x → r x ≤ (5+x-y)*(5+3*y) ∧
      (1 ≤ y → 8*(x+4) ≤ (5+x-y)*(5+3*y)) ∧
      (2 ≤ y → 11*(x+3) ≤ (5+x-y)*(5+3*y)) := by decide +kernel
  have row := tab ⟨n-6,by omega⟩ ⟨k,by omega⟩
  simp only [Nat.add_sub_of_le lo] at row
  exact row hk

theorem pair_zero (n k : Nat) (lo : 6 ≤ n) (hk : k < n) :
    (if k = 0 then r n else if k = 1 then r n-5 else 30) ≤
      min (r n-5*k) (s n-(r n-5*k)) := by
  unfold r s
  split
  · omega
  · split <;> omega

theorem pair_one (n h : Nat) (lo : 6 ≤ n) (hh : h ≤ 1) :
    let x := r n-13+(20+3*n)*h
    r n-13 ≤ min x (s n-x) := by
  unfold r s
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> simp <;> omega

def energy (n z o : Nat) :=
  z*(z-1)*r n^2 + 2*z*o*(r n-5)^2 + o*(o-1)*(r n-13)^2 +
    1800*z*(23-n-z-o)

def t (n z o : Nat) := (10000^2 * energy n z o).sqrt / d n

theorem norm_floor (n z o : Nat) :
    (t n z o * d n)^2 ≤ 10000^2 * energy n z o := by
  unfold t
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.div_mul_le_self _ _)
    (Nat.div_mul_le_self _ _)) (Nat.sqrt_le _)

def base (n z o : Nat) :=
  5^(n-1)*(20+3*n)*d n^z*(6*s n-8*(n+4))^o*
    (6*s n-11*(n+3))^(23-n-z-o)

-- y = a/b for the rounded norm, with c = 19/20 or 1.
def a (n z o : Nat) := 15*t n z o^2
def b (n z o : Nat) := 10000*(300000 + (if 13 ≤ n then 19 else 20)*t n z o)
def gain (n z o : Nat) :=
  2*b n z o^2 + 2*a n z o*b n z o + a n z o^2

def sparse (n : Nat) := if n = 6 then 1 else n-4
def zeroFloor (n : Nat) :=
  if n ≤ 8 then 0 else if n ≤ 11 then 2*n-17 else if n = 12 then 6 else 8

def passes (n z o : Nat) : Bool :=
  decide (n ≤ 13 ∧ sparse n ≤ z+o ∧ zeroFloor n ≤ z)

def check (n z o : Nat) : Bool :=
  if 23 < n+z+o then true else if passes n z o then true else
    decide (base n z o * (2*b n z o^2) <
      662671875^2 * (s n^(23-n)*gain n z o))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem table : ∀ i : Fin 9, ∀ j k : Fin 18,
    check (6+i.val) j.val k.val = true := by decide +kernel

theorem profile (n z o value : Nat) (lo : 6 ≤ n) (hi : n ≤ 14)
    (size : n+z+o ≤ 23) (target : 662671875^2 ≤ value)
    (bound : value * (s n^(23-n)*gain n z o) ≤ base n z o * (2*b n z o^2)) :
    n ≤ 13 ∧ sparse n ≤ z+o ∧ zeroFloor n ≤ z := by
  have row := table ⟨n-6,by omega⟩ ⟨z,by omega⟩ ⟨o,by omega⟩
  simp only [Nat.add_sub_of_le lo, check, ite_eq_right (Nat.not_lt.mpr size)] at row
  by_cases h : passes n z o = true
  · exact of_decide_eq_true h
  rw [ite_eq_right h] at row
  exact False.elim ((Nat.not_lt.mpr
    (Nat.le_trans (Nat.mul_le_mul_right _ target) bound)) (of_decide_eq_true row))

theorem large (n value : Nat) (lo : 15 ≤ n) (hi : n ≤ 23)
    (bound : value * s n^(23-n) ≤ 5^(n-1)*(20+3*n)*d n^(23-n)) :
    value < 662671875^2 := by
  have tab : ∀ i : Fin 9, let x := 15+i.val
    5^(x-1)*(20+3*x)*d x^(23-x) < 662671875^2 * s x^(23-x) := by decide +kernel
  have row := tab ⟨n-15,by omega⟩
  simp only [Nat.add_sub_of_le lo] at row
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bound row)

-- In the zero-neighbor block the two possible entries are -90 and 205.
def entry (edge : Bool) : Int := if edge then 205 else -90

theorem triangle_cost : ∀ i j k : Bool,
    16 * (entry i * entry j * entry k + 90^3) ≤
    1680 * (entry i^2 + entry j^2 + entry k^2 - 3*90^2) := by decide +kernel

-- Sums over unordered pairs and unordered triples, respectively.
theorem cubic_loss (pairs triples squares products : Int)
    (summed : 16*(products + triples*90^3) ≤
      1680*8*(squares - pairs*90^2)) :
    1680*(pairs*90^2) + 2*(triples*90^3) ≤ 1680*squares - 2*products := by
  simp only [Int.reducePow] at *
  omega

-- loss is a lower estimate of the Schur diagonal correction, scaled by 3525.
theorem remaining_diagonal (k loss : Nat) (pos : 1 ≤ k) (hi : k < 13)
    (one : k = 1 → 8*85^2 ≤ loss) :
    1770*3525 ≤ (1618 + (18-k)*(5+3*k))*3525 + loss := by
  by_cases h : k = 1
  · have := one h
    subst k
    omega
  have hd := (diagonal 13 k (by decide) (by decide) hi).2.2 (by omega)
  change 176 ≤ (18-k)*(5+3*k) at hd
  omega

-- y = num / den for the cubic trace bound at the empty graph.
def num (z : Nat) :=
  z*(z-1)*90^2*3*1680 + 2*z*(z-1)*(z-2)*90^3
def den : Nat := 6*1680^3
def divisor (z : Nat) :=
  295^10 * (2*den^2 + 2*num z*den + num z^2)
def cap (z : Nat) :=
  5^12 * 59 * 1680^z * 1618^(10-z) * (2*den^2)

theorem exclude_thirteen (z value : Nat) (lo : 8 ≤ z) (hi : z ≤ 10)
    (bound : value * divisor z ≤ cap z) : value < 662671875^2 := by
  have tab : ∀ i : Fin 3, cap (8+i.val) < 662671875^2 * divisor (8+i.val) :=
    by decide +kernel
  have row := tab ⟨z-8, by omega⟩
  simp only [Nat.add_sub_of_le lo] at row
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bound row)

theorem improved_profile (n z o value : Nat) (lo : 6 ≤ n) (hi : n ≤ 14)
    (size : n+z+o ≤ 23) (target : 662671875^2 ≤ value)
    (bound : value * (s n^(23-n)*gain n z o) ≤ base n z o * (2*b n z o^2))
    (cubic : n = 13 → value * divisor z ≤ cap z) : n ≤ 12 := by
  obtain ⟨hn, _, hz⟩ := profile n z o value lo hi size target bound
  by_cases h : n = 13
  · subst n
    exact False.elim (Nat.not_lt.mpr target
      (exclude_thirteen z value hz (by omega) (cubic rfl)))
  omega

end Hadamard.CliqueProfile
