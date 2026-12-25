import Init

/-! One-pebble certificates on G □ K_n. Lists use the same vertex order
in each copy of G. The first copy contains the requested target. -/
namespace Pebbling.Clique

abbrev Pile := List Nat

/-- Send every donor pair across its matching edge. -/
inductive Sweep : Pile → Pile → Pile → Prop
  | nil : Sweep [] [] []
  | cons (x y) {a b c} : Sweep a b c →
      Sweep (x :: a) (y :: b) ((x + y/2) :: c)

theorem sweep_exists {a b : Pile} (h : a.length = b.length) :
    ∃ c, Sweep a b c := by
  induction a generalizing b with
  | nil => cases b <;> simp_all; exact ⟨[], .nil⟩
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      obtain ⟨c,hc⟩ := ih (b := b) (by simpa using h)
      exact ⟨_, .cons x y hc⟩

/-- A vacant donor vertex saves one unit of rounding loss. -/
theorem Sweep.bound {a b c} (s : Sweep a b c) :
    c.length = a.length ∧ 2*a.sum + b.sum ≤ 2*c.sum + b.length ∧
      (0 ∈ b → 2*a.sum + b.sum < 2*c.sum + b.length) := by
  induction s with
  | nil => simp
  | cons x y s ih =>
    simp only [List.length_cons, List.sum_cons, List.mem_cons]
    refine ⟨by omega, by omega, ?_⟩
    rintro (h|h)
    · omega
    · have := ih.2.2 h
      omega

inductive Gather : Pile → List Pile → Pile → Prop
  | done (a) : Gather a [] a
  | step {a b c ds z} : Sweep a b c → Gather c ds z → Gather a (b :: ds) z

def mass (ds : List Pile) := (ds.map List.sum).sum

theorem gather_bound (a : Pile) (ds : List Pile) (N : Nat)
    (size : a.length = N+1)
    (shape : ∀ b ∈ ds, b.length = N+1) (vacant : ∀ b ∈ ds, 0 ∈ b) :
    ∃ z, Gather a ds z ∧ z.length = N+1 ∧
      2*a.sum + mass ds ≤ 2*z.sum + ds.length*N := by
  induction ds generalizing a with
  | nil => exact ⟨a, .done a, size, by simp [mass]⟩
  | cons b ds ih =>
    have l := shape b (by simp)
    obtain ⟨c,s⟩ := sweep_exists (size.trans l.symm)
    obtain ⟨len,_,loss⟩ := s.bound
    specialize loss (vacant b (by simp))
    obtain ⟨z,g,w,h⟩ := ih c (len.trans size)
      (fun x hx => shape x (by simp [hx])) (fun x hx => vacant x (by simp [hx]))
    refine ⟨z, .step s g, w, ?_⟩
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

private theorem singles (a : Pile) (h : ∀ x ∈ a, x < 2) : a.sum ≤ a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    specialize ih h.2
    simp only [List.sum_cons, List.length_cons]
    omega

/-- Relay supplies a full non-target copy and a pair anywhere.
The matching clique edge (if needed) starts a pair in that copy.
A simple path in connected G carries it to the target coordinate. -/
def Relay (a : Pile) (ds : List Pile) : Prop :=
  (∃ b ∈ ds, 0 ∉ b) ∧ ∃ c ∈ a :: ds, ∃ x ∈ c, 2 ≤ x

theorem product_bound (a : Pile) (ds : List Pile) (N p : Nat)
    (size : a.length = N+1) (shape : ∀ b ∈ ds, b.length = N+1)
    (large : max ((ds.length+1)*(N+1)) (2*p-1 + ds.length*N) ≤ a.sum + mass ds) :
    0 ∈ a → Relay a ds ∨ ∃ z, Gather a ds z ∧ z.length = N+1 ∧ p ≤ z.sum := by
  intro empty
  by_cases full : ∃ b ∈ ds, 0 ∉ b
  · left
    refine ⟨full, ?_⟩
    apply Classical.byContradiction
    intro no
    have small (c) (hc : c ∈ a :: ds) (x) (hx : x ∈ c) : x < 2 :=
      Nat.lt_of_not_ge (fun h => no ⟨c,hc,x,hx,h⟩)
    have weak : a.sum < a.length := by
      have h := small a (by simp)
      clear small no full large shape size
      induction a with
      | nil => simp at empty
      | cons x xs ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at h
        simp only [List.mem_cons] at empty
        have := singles xs h.2
        simp only [List.sum_cons, List.length_cons]
        rcases empty with e|e
        · omega
        · specialize ih e h.2
          omega
    have rest : mass ds ≤ ds.length*(N+1) := by
      clear large full no
      induction ds with
      | nil => simp [mass]
      | cons b ds ih =>
        have l := shape b (by simp)
        have := singles b (small b (by simp))
        specialize ih (fun c hc => shape c (by simp [hc]))
          (fun c hc => small c (by simp only [List.mem_cons] at *; rcases hc with h|h <;> simp [h]))
        simp only [mass, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
        omega
    rw [Nat.succ_mul] at large
    omega
  · right
    obtain ⟨z,g,w,h⟩ := gather_bound a ds N size shape
      (fun b hb => Classical.byContradiction (fun e => full ⟨b,hb,e⟩))
    exact ⟨z,g,w,by omega⟩

end Pebbling.Clique


namespace Pebbling.Clique

/-- With n = d+2 copies, the sufficient condition is
n + (n-2)*(p-|G|) ≥ |G|. -/
theorem graham (a : Pile) (ds : List Pile) (N p d : Nat)
    (size : a.length = N+1) (shape : ∀ b ∈ ds, b.length = N+1)
    (copies : ds.length = d+1) (base : N+1 ≤ p)
    (saving : N+1 ≤ d+2 + d*(p-(N+1)))
    (large : (d+2)*p ≤ a.sum + mass ds) (empty : 0 ∈ a) :
    Relay a ds ∨ ∃ z, Gather a ds z ∧ z.length = N+1 ∧ p ≤ z.sum := by
  apply product_bound a ds N p size shape _ empty
  rw [copies]
  have h := Nat.mul_le_mul_left (d+2) base
  rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one] at saving
  have h' := Nat.mul_le_mul_left d base
  rw [Nat.mul_add, Nat.mul_one] at h'
  rw [Nat.add_mul d 2 (N+1), Nat.succ_mul d N]
  rw [Nat.add_mul d 2 p] at large
  rw [Nat.add_mul d 2 p, Nat.add_mul d 2 (N+1)] at h
  omega

/-- Path stocks in travel order, with a final matching edge to the
requested target. Each recursive step pays for the next arrival. -/
inductive Carry : List Nat → Prop
  | last (x) : 2 ≤ x → Carry [x]
  | next (x y xs) : 2 ≤ x → Carry ((y+1) :: xs) → Carry (x :: y :: xs)

theorem relay_path (x : Nat) (xs : List Nat) (pair : 2 ≤ x) (full : 0 ∉ xs) :
    Carry (x :: xs) := by
  induction xs generalizing x with
  | nil => exact .last x pair
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at full
    exact .next x y ys pair (ih (y+1) (by omega) full.2)

end Pebbling.Clique

namespace Pebbling.Clique

def sent (b : Pile) := (b.map (· / 2)).sum

theorem Sweep.exact_mass {a b c} (s : Sweep a b c) :
    c.sum = a.sum + sent b := by
  induction s with
  | nil => rfl
  | cons x y s ih =>
    simp only [sent,List.map_cons,List.sum_cons] at *
    omega

/-- A donor paying twice the quota can finish across the matching edge.
Otherwise charge at most p per donor to the initial product budget. -/
theorem quota_product (a : Pile) (ds : List Pile) (p : Nat)
    (double : Pile → Prop)
    (shape : ∀ b ∈ ds, b.length = a.length)
    (localBound : ∀ b ∈ ds, double b ∨ b.sum ≤ sent b + p)
    (large : (ds.length+1)*p ≤ a.sum + mass ds) :
    (∃ b ∈ ds, double b) ∨
      ∃ z, Gather a ds z ∧ z.length = a.length ∧ p ≤ z.sum := by
  induction ds generalizing a with
  | nil => exact Or.inr ⟨a,.done a,rfl,by simpa [mass] using large⟩
  | cons b ds ih =>
    rcases localBound b (by simp) with win | loss
    · exact Or.inl ⟨b,by simp,win⟩
    obtain ⟨c,s⟩ := sweep_exists (shape b (by simp)).symm
    have len := s.bound.1
    have budget : (ds.length+1)*p ≤ c.sum + mass ds := by
      rw [List.length_cons,Nat.succ_mul] at large
      rw [s.exact_mass]
      simp only [mass,List.map_cons,List.sum_cons] at *
      omega
    rcases ih c (fun x hx => (shape x (by simp [hx])).trans len.symm)
      (fun x hx => localBound x (by simp [hx])) budget with ⟨x,h,w⟩ | ⟨z,g,l,h⟩
    · exact Or.inl ⟨x,by simp [h],w⟩
    · exact Or.inr ⟨z,.step s g,l.trans len,h⟩

end Pebbling.Clique
