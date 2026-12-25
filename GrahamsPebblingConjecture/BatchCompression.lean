import Init

namespace Pebbling.Batch

/-- Background includes all other piles' arrivals at the allowed exits. -/
def output : List Nat → List Nat → Nat
  | [], _ => 0
  | x::xs, bg => (x + bg.headD 0)/2 + output xs bg.tail

theorem strip (xs bg : List Nat) (h : xs.length < xs.sum) :
    ∃ ys, ys.length = xs.length ∧ ys.sum + 2 = xs.sum ∧
      output ys bg + 1 = output xs bg := by
  induction xs generalizing bg with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons] at h
    by_cases p : 2 ≤ x
    · refine ⟨(x-2)::xs, rfl, ?_, ?_⟩
      · simp only [List.sum_cons]; omega
      · simp only [output]; omega
    obtain ⟨ys,l,s,e⟩ := ih bg.tail (by omega)
    refine ⟨x::ys, ?_, ?_, ?_⟩
    · simp [l]
    · simp only [List.sum_cons]; omega
    · simp only [output]; omega

def Attains (d n q : Nat) (bg : List Nat) :=
  ∃ xs : List Nat, xs.length = d ∧ xs.sum = n ∧ q ≤ output xs bg

theorem compress {d r : Nat} (pos : 0 < d) (cap : d ≤ r+1)
    (k q : Nat) (bg : List Nat) :
    Attains d (r+2*k) (q+k) bg ↔ Attains d r q bg := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    constructor
    · rintro ⟨xs,l,s,b⟩
      obtain ⟨ys,t,u,v⟩ := strip xs bg (by omega)
      exact ⟨ys,t.trans l,by omega,by omega⟩
    · rintro ⟨xs,l,s,b⟩
      cases xs with
      | nil => simp at l; omega
      | cons x xs =>
        refine ⟨(x+2)::xs,l,?_,?_⟩
        · simp only [List.sum_cons] at *; omega
        · simp only [output] at *; omega

/-- Integer cutoff used by compressed_route, including small piles. -/
theorem cutoff (d n q : Nat) (pos : 0 < d) (bg : List Nat) :
    let k := (n + 1 - d) / 2
    let r := n - 2*k
    r ≤ d ∧ n = r + 2*k ∧
      (Attains d n (q+k) bg ↔ Attains d r q bg) := by
  intro k r
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : n < d
  · have hk : k = 0 := by omega
    simp [r, hk]
  have e : r + 2*k = n := by omega
  have t := compress (d := d) (r := r) pos (by omega) k q bg
  rw [e] at t
  exact t

end Pebbling.Batch
