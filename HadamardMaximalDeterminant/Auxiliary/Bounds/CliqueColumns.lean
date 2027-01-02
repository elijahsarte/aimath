import Init

namespace Hadamard.CliqueColumns

-- Block sums for sizes 9,5,5,2,2. Each index counts positive entries.
structure Column where
  i : Fin 10
  j : Fin 6
  k : Fin 6
  l : Fin 3
  m : Fin 3

def entry (n i : Nat) : Int := 2 * (i : Int) - n

def cross (z : Column) : Int :=
  (entry 5 z.j + entry 5 z.k) * (entry 2 z.l + entry 2 z.m)

def valid (z : Column) : Bool :=
  let a := entry 9 z.i
  let b := entry 5 z.j
  let c := entry 5 z.k
  let d := entry 2 z.l
  let e := entry 2 z.m
  25*(5*a^2 + 7*(b^2+c^2) + 10*(d^2+e^2) - 210) ==
    (5*a + 7*(b+c) + 10*(d+e))^2

set_option maxHeartbeats 8000000 in
theorem column_bound (z : Column) (h : valid z = true) : 0 ≤ cross z := by
  cases z with
  | mk i j k l m =>
    revert h
    revert m l k j i
    decide +kernel

theorem impossible (zs : List Column) (h : ∀ z ∈ zs, valid z = true)
    (total : (zs.map cross).sum = -40) : False := by
  suffices hx : 0 ≤ (zs.map cross).sum by omega
  clear total
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (column_bound z (h z (by simp)))
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

end Hadamard.CliqueColumns
