import Init

namespace Hadamard.Sunflower

-- Column sums on the hub, three petals, seven isolated rows and ten-clique.
structure Column where
  hub : Fin 2
  petals : Fin 4
  isolated : Fin 8
  large : Fin 11

def x (c : Column) : Int := 2 * (c.petals.val : Int) - 3
def y (c : Column) : Int := 2 * (c.isolated.val : Int) - 7

def residual (c : Column) : Int :=
  let z := 2 * (c.hub.val : Int) + 1
  let b := 2 * (c.large.val : Int) - 10
  let v := 5 * x c
  let u := v + 5 * y c + 2 * b
  let loss := 195 * (2*b*b - 40) + 300*z*v - 15*v*v + 450*z*z
  9075 * loss - 5 * (195*u + 15*(30*z - 3*v))^2

set_option maxHeartbeats 8000000 in
theorem energy (c : Column) (h : residual c = 0) : x c ^ 2 + y c ^ 2 ≥ 10 := by
  have check : ∀ a : Fin 2, ∀ i : Fin 4, ∀ j : Fin 8, ∀ b : Fin 11,
      let p : Column := ⟨a, i, j, b⟩
      x p ^ 2 + y p ^ 2 < 10 → residual p ≠ 0 := by
    unfold residual x y
    decide +kernel
  have := check c.hub c.petals c.isolated c.large
  change x c ^ 2 + y c ^ 2 < 10 → residual c ≠ 0 at this
  omega

theorem total (cs : List Column) (h : ∀ c ∈ cs, residual c = 0) :
    (cs.map (fun c => x c ^ 2)).sum + (cs.map (fun c => y c ^ 2)).sum ≥
      10 * (cs.length : Int) := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    have step := energy c (h c (by simp))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    omega

theorem impossible (cs : List Column) (n : cs.length = 23)
    (h : ∀ c ∈ cs, residual c = 0)
    (petals : (cs.map (fun c => x c ^ 2)).sum = 63)
    (isolated : (cs.map (fun c => y c ^ 2)).sum = 119) : False := by
  have := total cs h
  omega


-- Rows are indexed separately even when the compressed profiles coincide.
def dot {α : Type} (cs : List α) (f g : α → Int) : Int :=
  (cs.map (fun c => f c * g c)).sum

def groupSum {α ι : Type} (s : ι → α → Int) (rs : List ι) (c : α) : Int :=
  (rs.map (fun i => s i c)).sum

variable {α ι : Type}

theorem dot_add (cs : List α) (f g h : α → Int) :
    dot cs f (fun c => g c + h c) = dot cs f g + dot cs f h := by
  unfold dot
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add (f c)]
    omega

theorem dot_swap (cs : List α) (f g : α → Int) : dot cs f g = dot cs g f := by
  unfold dot
  simp only [Int.mul_comm (f _) (g _)]

theorem zeroSum (cs : List α) : (cs.map (fun _ => (0 : Int))).sum = 0 := by
  induction cs <;> simp_all

theorem cross (cs : List α) (s : ι → α → Int) (rs : List ι) (i : ι) (d : Int)
    (h : ∀ j ∈ rs, dot cs (s i) (s j) = d) :
    dot cs (s i) (groupSum s rs) = (rs.length : Int) * d := by
  induction rs with
  | nil => simp [dot, groupSum, zeroSum]
  | cons j rs ih =>
    have step := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    have head := h j (by simp)
    change dot cs (s i) (fun c => s j c + groupSum s rs c) = _
    rw [dot_add, head, step]
    simp [Int.add_mul, Int.add_comm]

theorem gramEnergy [DecidableEq ι] (cs : List α) (s : ι → α → Int) (rs : List ι)
    (d : Int) (nd : rs.Nodup)
    (gram : ∀ i ∈ rs, ∀ j ∈ rs, dot cs (s i) (s j) = if i = j then 23 else d) :
    dot cs (groupSum s rs) (groupSum s rs) =
      (rs.length : Int) * 23 + rs.length * (rs.length * d) - rs.length * d := by
  induction rs with
  | nil => simp [dot, groupSum, zeroSum]
  | cons i rs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    have self := gram i (by simp) i (by simp)
    simp at self
    have mixed := cross cs s rs i d (by
      intro j hj
      have ne : i ≠ j := fun e => fresh (e.symm ▸ hj)
      simpa [ne] using gram i (by simp) j (List.mem_cons_of_mem _ hj))
    have rest := ih nd fun j hj k hk =>
      gram j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)
    let f := fun c => s i c + groupSum s rs c
    change dot cs f (fun c => s i c + groupSum s rs c) = _
    rw [dot_add, dot_swap cs f, dot_swap cs f]
    unfold f
    rw [dot_add, dot_add, self, mixed, dot_swap cs (groupSum s rs) (s i), mixed, rest]
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul,
      Int.one_mul, Int.mul_add]
    omega

structure RowGroup [DecidableEq ι] (cs : List α) (s : ι → α → Int)
    (m : Nat) (value : α → Int) (d : Int) where
  rows : List ι
  size : rows.length = m
  distinct : rows.Nodup
  gram : ∀ i ∈ rows, ∀ j ∈ rows, dot cs (s i) (s j) = if i = j then 23 else d
  sums : groupSum s rows = value

theorem RowGroup.energyTotal [DecidableEq ι] {cs : List α} {s : ι → α → Int}
    {m : Nat} {value : α → Int} {d : Int} (g : RowGroup cs s m value d) :
    (cs.map (fun c => value c ^ 2)).sum = (m : Int) * 23 + m * (m * d) - m * d := by
  have h := gramEnergy cs s g.rows d g.distinct g.gram
  rw [g.size, g.sums] at h
  simpa [dot, Int.pow_succ] using h

theorem impossibleFromRows [DecidableEq ι] (cs : List α) (s : ι → α → Int)
    (profile : α → Column) (n : cs.length = 23)
    (h : ∀ c ∈ cs, residual (profile c) = 0)
    (petals : RowGroup cs s 3 (x ∘ profile) (-1))
    (isolated : RowGroup cs s 7 (y ∘ profile) (-1)) : False := by
  apply impossible (cs.map profile) (by simpa using n)
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact h c hc
  · simpa [List.map_map, Function.comp_def] using petals.energyTotal
  · simpa [List.map_map, Function.comp_def] using isolated.energyTotal

-- Three hub rows, four singleton petals and tail (8,4,1,1,1,1).
theorem modularObstruction (cs : List α) (z b : α → Int)
    (n : cs.length = 23)
    (support : ∀ c ∈ cs, z c ^ 2 + 2 * b c ^ 2 = 9 ∨ z c ^ 2 + 2 * b c ^ 2 = 41)
    (hub : (cs.map (fun c => z c ^ 2)).sum = 87)
    (four : (cs.map (fun c => b c ^ 2)).sum = 128) : False := by
  have congruence : ((cs.map (fun c => z c ^ 2)).sum +
      2 * (cs.map (fun c => b c ^ 2)).sum - 9 * (cs.length : Int)) % 32 = 0 := by
    clear n hub four
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have step := support c (by simp)
      have rest := ih fun d hd => support d (List.mem_cons_of_mem _ hd)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
        Int.natCast_one]
      omega
  omega


namespace Modular

structure Profile where
  hub : Fin 2
  petals : Fin 5
  isolated : Fin 5
  eight : Fin 9
  four : Fin 5

def z (p : Profile) : Int := 2 * (p.hub.val : Int) + 1
def b (p : Profile) : Int := 2 * (p.four.val : Int) - 4

def equation (p : Profile) : Int :=
  let x := 2 * (p.petals.val : Int) - 4
  let y := 2 * (p.isolated.val : Int) - 4
  let a := 2 * (p.eight.val : Int) - 8
  let loss := 72*a*a + 104*b p*b p - 1560 + 260*z p*x - 65*x*x + 52*z p*z p
  363*loss - 5*(65*x + 78*y + 36*a + 52*b p + 26*z p)^2

set_option maxHeartbeats 30000000 in
theorem support (p : Profile) (h : equation p = 0) :
    z p ^ 2 + 2 * b p ^ 2 = 9 ∨ z p ^ 2 + 2 * b p ^ 2 = 41 := by
  have check : ∀ i : Fin 2, ∀ j : Fin 5, ∀ u v : Fin 5, ∀ w : Fin 9,
      let q : Profile := ⟨i, u, v, w, j⟩
      equation q = 0 → z q ^ 2 + 2 * b q ^ 2 = 9 ∨ z q ^ 2 + 2 * b q ^ 2 = 41 := by
    unfold equation z b
    decide +kernel
  exact check p.hub p.four p.petals p.isolated p.eight h

theorem impossibleFromRows [DecidableEq ι] (cs : List α) (s : ι → α → Int)
    (p : α → Profile) (n : cs.length = 23)
    (h : ∀ c ∈ cs, equation (p c) = 0)
    (hub : RowGroup cs s 3 (z ∘ p) 3)
    (four : RowGroup cs s 4 (b ∘ p) 3) : False := by
  apply modularObstruction cs (z ∘ p) (b ∘ p) n
  · exact fun c hc => support (p c) (h c hc)
  · exact hub.energyTotal
  · exact four.energyTotal

end Modular
end Hadamard.Sunflower
