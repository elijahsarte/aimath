import Init

/-! Exact forward pebbling capacity of a chain of complete bipartite layers.
Incoming pebbles are individual arrivals, already paid for upstream. -/
namespace Pebbling.Layer

def pairs : List Nat → Nat
  | [] => 0
  | x :: xs => x / 2 + pairs xs

def odds : List Nat → Nat
  | [] => 0
  | x :: xs => x % 2 + odds xs

def capacity (xs : List Nat) (b : Nat) :=
  pairs xs + min b ((b + odds xs) / 2)

/-- Split at most b arrivals among the piles and emit k pebbles. -/
inductive Emit : List Nat → Nat → Nat → Prop
  | nil (b) : Emit [] b 0
  | cons {xs b k} (x a t : Nat) (paid : 2 * t ≤ x + a)
      (rest : Emit xs b k) : Emit (x :: xs) (a + b) (t + k)

theorem upper {xs b k} (h : Emit xs b k) : k ≤ capacity xs b := by
  induction h with
  | nil => simp [capacity, pairs, odds]
  | cons x a t paid rest ih =>
    unfold capacity at *
    simp only [pairs, odds]
    omega

/-- Spend one arrival on each odd pile while possible. The last pile
absorbs every remaining arrival, including any unusable singleton. -/
theorem sharp (xs : List Nat) (ne : xs ≠ []) (b : Nat) :
    Emit xs b (capacity xs b) := by
  induction xs generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      have eq : capacity [x] b = (x + b) / 2 := by
        simp only [capacity, pairs, odds]
        omega
      rw [eq]
      simpa using Emit.cons x b ((x + b) / 2) (by omega) (Emit.nil 0)
    · let a := min b (x % 2)
      have eq : capacity (x :: xs) b = (x + a) / 2 + capacity xs (b - a) := by
        simp only [capacity, pairs, odds, a]
        omega
      have split : a + (b - a) = b := by unfold a; omega
      have h := Emit.cons x a ((x + a) / 2) (by omega) (ih empty (b - a))
      rw [split] at h
      rw [eq]
      exact h

/-- Invert the two independent bounds on extra pairs. -/
def need (xs : List Nat) (k : Nat) :=
  let d := k - pairs xs
  max d (2 * d - odds xs)

theorem inverse (xs : List Nat) (b k : Nat) :
    k ≤ capacity xs b ↔ need xs k ≤ b := by
  simp only [capacity, need]
  omega

inductive Through : List (List Nat) → Nat → Nat → Prop
  | done (b) : Through [] b b
  | step {xs layers b k n} (first : Emit xs b k) (tail : Through layers k n) :
      Through (xs :: layers) b n

def required : List (List Nat) → Nat → Nat
  | [], goal => goal
  | xs :: layers, goal => need xs (required layers goal)

theorem exact_threshold (layers : List (List Nat)) (valid : [] ∉ layers)
    (b goal : Nat) :
    (∃ n, Through layers b n ∧ goal ≤ n) ↔ required layers goal ≤ b := by
  induction layers generalizing b with
  | nil =>
    constructor
    · rintro ⟨n, h, hn⟩
      cases h
      exact hn
    · exact fun h => ⟨b, .done b, h⟩
  | cons xs layers ih =>
    have ne : xs ≠ [] := by intro h; subst xs; simp at valid
    have tail : [] ∉ layers := fun h => valid (List.mem_cons_of_mem _ h)
    rw [required, ← inverse]
    constructor
    · rintro ⟨n, h, hn⟩
      cases h with
      | step first rest =>
        exact Nat.le_trans ((ih tail _).mp ⟨n, rest, hn⟩) (upper first)
    · intro h
      obtain ⟨n, rest, hn⟩ := (ih tail _).mpr h
      exact ⟨n, .step (sharp xs ne b) rest, hn⟩

/-- Increase one pile by d. -/
inductive AddPile (d : Nat) : List Nat → List Nat → Prop
  | here (x xs) : AddPile d (x :: xs) ((x + d) :: xs)
  | there (x) {xs ys} : AddPile d xs ys → AddPile d (x :: xs) (x :: ys)

theorem add_sum {d xs ys} (h : AddPile d xs ys) : ys.sum = xs.sum + d := by
  induction h <;> simp only [List.sum_cons] <;> omega

theorem pair_gain {xs ys} (h : AddPile 2 xs ys) (b : Nat) :
    capacity ys b = capacity xs b + 1 := by
  have stats : pairs ys = pairs xs + 1 ∧ odds ys = odds xs := by
    induction h <;> simp only [pairs, odds] <;> omega
  unfold capacity
  omega

theorem single_gain {xs ys} (h : AddPile 1 xs ys) (b : Nat) :
    capacity ys b ≤ capacity xs (b + 1) := by
  have stats : (pairs ys = pairs xs ∧ odds ys = odds xs + 1) ∨
      (pairs ys = pairs xs + 1 ∧ odds xs = odds ys + 1) := by
    induction h <;> simp only [pairs, odds] <;> omega
  unfold capacity
  omega

abbrev Rows := List (List Nat)

/-- The last row collects arrivals. Earlier rows emit pairs. -/
def potential : Rows → Nat → Nat
  | [], b => b
  | [xs], b => xs.sum + b
  | xs :: ys :: rest, b => potential (ys :: rest) (capacity xs b)

theorem monotone_input (rows : Rows) {a b : Nat} (h : a ≤ b) :
    potential rows a ≤ potential rows b := by
  induction rows generalizing a b with
  | nil => exact h
  | cons xs rest ih =>
    cases rest with
    | nil => simp only [potential]; omega
    | cons ys tail =>
      simp only [potential]
      apply ih
      unfold capacity
      omega

theorem spend {xs ys} (h : AddPile 2 xs ys) (rest : Rows)
    {a b : Nat} (hab : a ≤ b + 1) :
    potential (xs :: rest) a ≤ potential (ys :: rest) b := by
  cases rest with
  | nil => simp only [potential, add_sum h]; omega
  | cons z zs =>
    simp only [potential, pair_gain h]
    apply monotone_input
    unfold capacity
    omega

theorem deposit {xs ys} (h : AddPile 1 xs ys) (rest : Rows) (b : Nat) :
    potential (ys :: rest) b ≤ potential (xs :: rest) (b + 1) := by
  cases rest with
  | nil => simp only [potential, add_sum h]; omega
  | cons z zs => exact monotone_input _ (single_gain h b)

/-- Allow both directions and even arbitrary edges inside each row. -/
inductive Move : Rows → Rows → Prop
  | forward {x X y Y} (r : Rows) : AddPile 2 x X → AddPile 1 y Y →
      Move (X :: y :: r) (x :: Y :: r)
  | backward {x X y Y} (r : Rows) : AddPile 1 x X → AddPile 2 y Y →
      Move (x :: Y :: r) (X :: y :: r)
  | within {x X Z} (r : Rows) : AddPile 2 x X → AddPile 1 x Z →
      Move (X :: r) (Z :: r)
  | later (x) {r s} : Move r s → Move (x :: r) (x :: s)

theorem move_bound {r s} (m : Move r s) (b : Nat) :
    potential s b ≤ potential r b := by
  induction m generalizing b with
  | forward rest p q =>
    simp only [potential, pair_gain p]
    exact deposit q rest _
  | backward rest p q =>
    apply spend q rest
    apply Nat.le_trans (single_gain p b)
    unfold capacity
    omega
  | within rest p q => exact Nat.le_trans (deposit q rest b) (spend p rest (Nat.le_refl _))
  | @later x r s m ih =>
    cases r with
    | nil => cases m
    | cons y ys =>
      cases s with
      | nil => cases m
      | cons z zs => exact ih (capacity x b)

inductive Play : Rows → Rows → Prop
  | stop (r) : Play r r
  | step {r s t} : Move r s → Play s t → Play r t

theorem play_bound {r s} (h : Play r s) (b : Nat) :
    potential s b ≤ potential r b := by
  induction h with
  | stop => exact Nat.le_refl _
  | step m _ ih => exact Nat.le_trans ih (move_bound m b)

theorem potential_threshold (layers : Rows) (t b goal : Nat) :
    goal ≤ potential (layers ++ [[t]]) b ↔ required layers (goal - t) ≤ b := by
  induction layers generalizing b with
  | nil => simp only [List.nil_append, potential, List.sum_cons, List.sum_nil, required]; omega
  | cons x r ih =>
    rw [required, ← inverse, ← ih (capacity x b)]
    cases r <;> rfl

theorem necessary {layers finalRows : Rows} {t u b : Nat}
    (h : Play (layers ++ [[t]]) (finalRows ++ [[u]])) :
    required layers (u - t) ≤ b := by
  apply (potential_threshold layers t b u).mp
  apply Nat.le_trans _ (play_bound h b)
  clear h
  induction finalRows generalizing b with
  | nil => simp [potential]
  | cons x r ih =>
    specialize ih (b := capacity x b)
    cases r <;> exact ih

/-- Every target stock attained by unrestricted play can be matched
by a forward allocation using only the source pairs. -/
theorem forward_dominates {layers finalRows : Rows} {source t u : Nat}
    (valid : [] ∉ layers)
    (h : Play ([source] :: (layers ++ [[t]])) (finalRows ++ [[u]])) :
    ∃ n, Through layers (source / 2) n ∧ u ≤ t + n := by
  have bound := necessary (layers := [source] :: layers) (b := 0) h
  rw [required, ← inverse] at bound
  simp only [capacity, pairs, Nat.zero_add, Nat.add_zero, Nat.zero_min] at bound
  obtain ⟨n, hn, le⟩ := (exact_threshold layers valid _ _).mpr bound
  exact ⟨n, hn, by omega⟩

end Pebbling.Layer

namespace Pebbling.Layer

/-! Order rows from the target outwards, with an implicit singleton
source beyond the last row. The target starts empty. -/
def flow : Rows → Nat → Nat
  | [], source => source / 2
  | x :: r, source => capacity x (flow r source)

def stock : Rows → Nat → Nat
  | [], source => source
  | x :: r, source => x.sum + stock r source

def extremal : List Nat → Nat → Nat
  | [], k => 2 * k + 1
  | w :: ws, k => max (w + extremal ws k) (extremal ws (2 * k + 1))

theorem growth (ws : List Nat) {a b : Nat} (h : a ≤ b) :
    extremal ws a + 2 * (b - a) ≤ extremal ws b := by
  induction ws generalizing a b with
  | nil => simp only [extremal]; omega
  | cons w ws ih =>
    have p := ih h
    have q := ih (a := 2*a+1) (b := 2*b+1) (by omega)
    simp only [extremal]
    omega

theorem stock_bound (r : Rows) (source k : Nat) (h : flow r source ≤ k) :
    stock r source ≤ extremal (r.map List.length) k := by
  induction r generalizing k with
  | nil => simp only [flow, stock, List.map_nil, extremal] at *; omega
  | cons x r ih =>
    have stats : x.sum = 2 * pairs x + odds x ∧ odds x ≤ x.length := by
      clear h
      induction x <;> simp only [List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, pairs, odds] <;> omega
    simp only [flow, capacity] at h
    simp only [stock, List.map_cons, extremal]
    specialize ih _ (Nat.le_refl _)
    by_cases enough : flow r source ≤ odds x
    · have p := growth (r.map List.length) (a := flow r source) (b := k) (by omega)
      omega
    · have p := growth (r.map List.length) (a := flow r source)
        (b := 2*k+1) (by omega)
      omega

theorem stock_sharp (ws : List Nat) (k : Nat) :
    ∃ r source, r.map List.length = ws ∧ flow r source = k ∧
      stock r source = extremal ws k := by
  induction ws generalizing k with
  | nil => exact ⟨[], 2*k+1, rfl, by simp only [flow]; omega, rfl⟩
  | cons w ws ih =>
    rw [extremal]
    rcases Nat.le_total (extremal ws (2*k+1)) (w + extremal ws k) with h | h
    · rw [Nat.max_eq_left h]
      obtain ⟨r,s,l,f,t⟩ := ih k
      have ones : (List.replicate w 1).sum = w ∧ pairs (List.replicate w 1) = 0 ∧
          odds (List.replicate w 1) = w := by
        clear h; induction w <;> simp only [List.replicate_succ, List.replicate_zero,
          List.sum_cons, List.sum_nil, pairs, odds] <;> first | decide | omega
      -- All singles preserve k arrivals only when w ≥ k.
      have g := growth ws (a := k) (b := 2*k+1) (by omega)
      refine ⟨List.replicate w 1 :: r,s,by simp [l], ?_, ?_⟩
      · simp only [flow, f, capacity]; omega
      · simp only [stock, t]; omega
    · rw [Nat.max_eq_right h]
      obtain ⟨r,s,l,f,t⟩ := ih (2*k+1)
      have zeros : (List.replicate w 0).sum = 0 ∧ pairs (List.replicate w 0) = 0 ∧
          odds (List.replicate w 0) = 0 := by
        clear h; induction w <;> simp only [List.replicate_succ, List.replicate_zero,
          List.sum_cons, List.sum_nil, pairs, odds] <;> first | decide | omega
      refine ⟨List.replicate w 0 :: r,s,by simp [l], ?_, ?_⟩
      · simp only [flow, f, capacity]; omega
      · simp only [stock, t]; omega

end Pebbling.Layer

namespace Pebbling.Layer

theorem flow_threshold (r : Rows) (source goal : Nat) :
    goal ≤ flow r source ↔ required r.reverse goal ≤ source / 2 := by
  have append (l : Rows) (x : List Nat) (n : Nat) :
      required (l ++ [x]) n = required l (need x n) := by
    induction l <;> simp_all [required]
  induction r generalizing goal with
  | nil => simp [flow, required]
  | cons x r ih =>
    rw [flow, inverse, List.reverse_cons, append]
    exact ih (need x goal)

theorem quota_guarantee {r : Rows} (valid : [] ∉ r) (source target k : Nat)
    (large : extremal (r.map List.length) k < stock r source + target) :
    ∃ n, Through r.reverse (source / 2) n ∧ k < target + n := by
  have enough : k + 1 - target ≤ flow r source := by
    apply Classical.byContradiction; intro fail
    have p := stock_bound r source (k - target) (by omega)
    have q := growth (r.map List.length) (a := k - target) (b := k) (by omega)
    omega
  obtain ⟨n,t,h⟩ := (exact_threshold r.reverse (by simpa using valid) _ _).mpr
    ((flow_threshold r source _).mp enough)
  exact ⟨n,t,by omega⟩

theorem quota_obstruction (ws : List Nat) (k : Nat) :
    ∃ r source, r.map List.length = ws ∧ stock r source = extremal ws k ∧
      ∀ finalRows u, Play ([source] :: (r.reverse ++ [[0]]))
        (finalRows ++ [[u]]) → u ≤ k := by
  obtain ⟨r,s,l,f,t⟩ := stock_sharp ws k
  refine ⟨r,s,l,t,?_⟩
  intro finalRows u h
  have b := necessary (layers := [s] :: r.reverse) (b := 0) h
  rw [required, ← inverse] at b
  simp only [Nat.sub_zero, capacity, pairs, Nat.zero_add, Nat.add_zero, Nat.zero_min] at b
  exact f ▸ (flow_threshold r s u).mpr b

end Pebbling.Layer
