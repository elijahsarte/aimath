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

namespace Pebbling.Layer

/-- A positive pair count supplies a legal origin. -/
private theorem take_pair (xs : List Nat) (h : 0 < pairs xs) :
    ∃ ys, AddPile 2 ys xs ∧ pairs xs = pairs ys + 1 := by
  induction xs with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    simp only [pairs] at h
    by_cases hx : 2 ≤ x
    · refine ⟨(x - 2) :: xs, ?_, by simp only [pairs]; omega⟩
      simpa [Nat.sub_add_cancel hx] using AddPile.here (d := 2) (x - 2) xs
    · obtain ⟨ys,p,e⟩ := ih (by omega)
      exact ⟨x :: ys, .there x p, by simp only [pairs]; omega⟩

/-- Fix one destination without losing the promised output. -/
private theorem fix_arrival {xs b k} (h : Emit xs b k) (ne : xs ≠ []) (pos : 0 < b) :
    ∃ ys, AddPile 1 xs ys ∧ Emit ys (b - 1) k := by
  induction h with
  | nil => contradiction
  | @cons xs b k x a t paid rest ih =>
    by_cases ha : 0 < a
    · refine ⟨(x+1) :: xs, .here x xs, ?_⟩
      rw [show a + b - 1 = a - 1 + b by omega]
      exact .cons _ _ _ (by omega) rest
    · have zero : a = 0 := by omega
      subst a
      simp only [Nat.zero_add] at *
      by_cases empty : xs = []
      · subst xs
        cases rest
        exact ⟨[x+1], .here x [], by simpa using Emit.cons (x+1) 0 t (by omega) (Emit.nil (b-1))⟩
      obtain ⟨ys,p,e⟩ := ih empty (by omega)
      exact ⟨x :: ys, .there x p, by simpa using Emit.cons x 0 t paid e⟩

private theorem Play.prefix {r s} (h : Play r s) (x) : Play (x :: r) (x :: s) := by
  induction h with
  | stop => exact .stop _
  | step m _ ih => exact .step (.later _ m) ih

/-- Execute an allocation with any upstream row that can pay for it. -/
theorem realize {layers b n} (h : Through layers b n) (valid : [] ∉ layers)
    (xs : List Nat) (pay : b ≤ pairs xs) (t : Nat) :
    ∃ finalRows, Play (xs :: (layers ++ [[t]])) (finalRows ++ [[t+n]]) := by
  induction h generalizing xs t with
  | done b =>
    induction b generalizing xs t with
    | zero => exact ⟨[xs], .stop _⟩
    | succ b ih =>
      obtain ⟨ys,p,e⟩ := take_pair xs (by omega)
      obtain ⟨r,h⟩ := ih ys (by omega) (t+1)
      rw [show t + (b+1) = t+1+b by omega]
      exact ⟨r, .step (.forward [] p (.here t [])) h⟩
  | @step row layers b k n first tail ih =>
    simp only [List.mem_cons, not_or] at valid
    have ne := Ne.symm valid.1
    have rest := ih valid.2
    clear ih valid
    induction b generalizing xs row with
    | zero =>
      have bound := upper first
      simp [capacity] at bound
      obtain ⟨r,h⟩ := rest row bound t
      exact ⟨xs :: r, h.prefix xs⟩
    | succ b loop =>
      obtain ⟨ys,p,e⟩ := take_pair xs (by omega)
      obtain ⟨z,q,f⟩ := fix_arrival first ne (by omega)
      have nz : z ≠ [] := by cases q <;> simp
      obtain ⟨r,h⟩ := loop f ys (by omega) nz
      exact ⟨r, .step (.forward _ p q) h⟩

/-- Exact reachability threshold, including a multi-vertex first row. -/
theorem play_threshold (layers : Rows) (valid : [] ∉ layers)
    (xs : List Nat) (t goal : Nat) :
    (∃ r u, Play (xs :: (layers ++ [[t]])) (r ++ [[u]]) ∧ goal ≤ u) ↔
      required layers (goal - t) ≤ pairs xs := by
  rw [← potential_threshold]
  constructor
  · rintro ⟨r,u,h,hu⟩
    have b := necessary (layers := xs :: layers) (b := 0) h
    rw [required, ← inverse, ← potential_threshold] at b
    simp [capacity] at b
    omega
  · rw [potential_threshold, ← exact_threshold layers valid]
    rintro ⟨n,h,enough⟩
    obtain ⟨r,p⟩ := realize h valid xs (Nat.le_refl _) t
    exact ⟨r,t+n,p,by omega⟩

/-- The upper half matching quota_obstruction, now for actual moves. -/
theorem quota_play {r : Rows} (valid : [] ∉ r) (source target k : Nat)
    (large : extremal (r.map List.length) k < stock r source + target) :
    ∃ rows u, Play ([source] :: (r.reverse ++ [[target]])) (rows ++ [[u]]) ∧ k < u := by
  obtain ⟨n,h,enough⟩ := quota_guarantee valid source target k large
  obtain ⟨rows,p⟩ := realize h (by simpa using valid) [source] (by simp [pairs]) target
  exact ⟨rows,target+n,p,enough⟩

end Pebbling.Layer

namespace Pebbling.Layer

/-- Adjacent exchanges preserve the full quota profile. -/
theorem extremal_perm {ws vs : List Nat} (h : ws.Perm vs) (k : Nat) :
    extremal ws k = extremal vs k := by
  induction h generalizing k with
  | nil => rfl
  | cons w _ ih => simp only [extremal, ih]
  | swap => simp only [extremal]; omega
  | trans _ _ ih jh => exact (ih k).trans (jh k)

/-- Replace the outer row by an odd singleton with the same pair budget. -/
def proxy (xs : List Nat) := 2 * pairs xs + 1

theorem proxy_bound (xs : List Nat) :
    xs.sum + 1 ≤ proxy xs + xs.length := by
  unfold proxy
  induction xs <;> simp only [List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, pairs] <;> omega

theorem proxy_play (r : Rows) (valid : [] ∉ r) (xs : List Nat) (t g : Nat) :
    (∃ rows u, Play (xs :: (r ++ [[t]])) (rows ++ [[u]]) ∧ g ≤ u) ↔
    (∃ rows u, Play ([proxy xs] :: (r ++ [[t]])) (rows ++ [[u]]) ∧ g ≤ u) := by
  rw [play_threshold r valid, play_threshold r valid]
  simp only [proxy, pairs]
  omega

/-- With m outer vertices the threshold is extremal ws k + m for quota k+1. -/
theorem wide_quota_play {r : Rows} (valid : [] ∉ r) (xs : List Nat) (t k : Nat)
    (large : extremal (r.map List.length) k + xs.length ≤ xs.sum + stock r 0 + t) :
    ∃ rows u, Play (xs :: (r.reverse ++ [[t]])) (rows ++ [[u]]) ∧ k < u := by
  have split : stock r (proxy xs) = stock r 0 + proxy xs := by
    clear large valid
    induction r <;> simp_all [stock, Nat.add_assoc]
  have bound := proxy_bound xs
  apply (proxy_play r.reverse (by simpa using valid) xs t (k+1)).mpr
  exact quota_play valid _ _ _ (by omega)

/-- Pad the sharp singleton obstruction with one stranded single per extra vertex. -/
theorem wide_quota_obstruction (ws : List Nat) (extra k : Nat) :
    ∃ r xs, r.map List.length = ws ∧ xs.length = extra + 1 ∧
      xs.sum + stock r 0 = extremal ws k + extra ∧
      ∀ finalRows u, Play (xs :: (r.reverse ++ [[0]]))
        (finalRows ++ [[u]]) → u ≤ k := by
  obtain ⟨r,s,l,f,t⟩ := stock_sharp ws k
  have split : stock r s = stock r 0 + s := by
    clear l f t
    induction r <;> simp_all [stock, Nat.add_assoc]
  have pad : (List.replicate extra 1).sum = extra ∧ pairs (List.replicate extra 1) = 0 := by
    induction extra <;> simp_all [List.replicate_succ, pairs, Nat.add_comm]
  refine ⟨r,s :: List.replicate extra 1,l,by simp,?_,?_⟩
  · rw [List.sum_cons, pad.1]; omega
  intro finalRows u h
  have b := necessary (layers := (s :: List.replicate extra 1) :: r.reverse) (b := 0) h
  rw [required, ← inverse] at b
  simp [capacity, pairs, pad.2] at b
  exact f ▸ (flow_threshold r s u).mpr b

end Pebbling.Layer

namespace Pebbling.Layer

/-- Both branches preserve midpoint convexity, including the doubled stride. -/
theorem extremal_midpoint (ws : List Nat) (a d : Nat) :
    2 * extremal ws (a+d) ≤ extremal ws a + extremal ws (a+d+d) := by
  induction ws generalizing a d with
  | nil => simp only [extremal]; omega
  | cons w ws ih =>
    have left := ih a d
    have right := ih (2*a+1) (2*d)
    rw [show 2*a+1+2*d = 2*(a+d)+1 by omega,
        show 2*(a+d)+1+2*d = 2*(a+d+d)+1 by omega] at right
    simp only [extremal]
    omega

theorem marginal_mono (ws : List Nat) {a b : Nat} (h : a ≤ b) :
    extremal ws (a+1) + extremal ws b ≤ extremal ws a + extremal ws (b+1) := by
  induction h with
  | refl => omega
  | @step b _ ih =>
    have := extremal_midpoint ws b 1
    rw [Nat.succ_eq_add_one]
    omega

theorem concentrate (ws : List Nat) (a b : Nat) :
    extremal ws a + extremal ws b ≤ extremal ws 0 + extremal ws (a+b) := by
  induction b with
  | zero => simp [Nat.add_comm]
  | succ b ih =>
    rw [← Nat.add_assoc]
    have := marginal_mono ws (a := b) (b := a+b) (by omega)
    omega

/-- Each entry is the maximum delivery of one fiber. The additive offset
is the number of extra vertices in its farthest row. -/
def fiberCost (ws : List Nat) (extra : Nat) (outputs : List Nat) :=
  (outputs.map fun k => extremal ws k + extra).sum

theorem fiber_bound (ws : List Nat) (extra : Nat) (outputs : List Nat) :
    fiberCost ws extra outputs + extremal ws 0 ≤
      outputs.length * (extremal ws 0 + extra) + extremal ws outputs.sum := by
  induction outputs with
  | nil => simp [fiberCost]
  | cons a tail ih =>
    have := concentrate ws a tail.sum
    simp only [fiberCost, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul] at *
    omega

theorem fiber_sharp (ws : List Nat) (extra n k : Nat) :
    ∃ outputs : List Nat, outputs.length = n+1 ∧ outputs.sum = k ∧
      fiberCost ws extra outputs =
        n * (extremal ws 0 + extra) + (extremal ws k + extra) := by
  refine ⟨k :: List.replicate n 0, by simp, ?_, ?_⟩
  · have z : (List.replicate n 0).sum = 0 := by
      induction n <;> simp_all [List.replicate_succ]
    simp [z]
  · have z : fiberCost ws extra (List.replicate n 0) =
        n * (extremal ws 0 + extra) := by
      induction n <;> simp_all [fiberCost, List.replicate_succ, Nat.succ_mul, Nat.add_comm]
    unfold fiberCost at *
    simp only [List.map_cons, List.sum_cons, z]
    omega

end Pebbling.Layer

namespace Pebbling.Layer

structure Fiber (ws : List Nat) (extra : Nat) where
  inner : Rows
  outer : List Nat
  target : Nat
  shape : inner.map List.length = ws
  width : outer.length = extra + 1
  valid : [] ∉ inner

variable {ws : List Nat} {extra : Nat}

def Fiber.mass (f : Fiber ws extra) := f.outer.sum + stock f.inner 0 + f.target

def Fiber.delivers (f : Fiber ws extra) (u : Nat) :=
  ∃ rows, Play (f.outer :: (f.inner.reverse ++ [[f.target]])) (rows ++ [[u]])

theorem Fiber.paid (f : Fiber ws extra) :
    ∃ u, f.delivers u ∧ f.mass ≤ extremal ws u + extra := by
  suffices ∀ d u, f.mass ≤ u + d → f.delivers u →
      ∃ v, f.delivers v ∧ f.mass ≤ extremal ws v + extra by
    exact this f.mass f.target (by omega) ⟨f.outer :: f.inner.reverse, by rw [List.cons_append]; exact .stop _⟩
  intro d
  induction d with
  | zero =>
    intro u h hu
    have := growth ws (a := 0) (b := u) (by omega)
    exact ⟨u, hu, by omega⟩
  | succ d ih =>
    intro u h hu
    by_cases enough : f.mass ≤ extremal ws u + extra
    · exact ⟨u, hu, enough⟩
    have large : extremal (f.inner.map List.length) u + f.outer.length ≤ f.mass := by
      rw [f.shape, f.width]
      omega
    obtain ⟨rows,v,p,hv⟩ := wide_quota_play f.valid f.outer f.target u large
    exact ih v (by omega) ⟨rows,p⟩

inductive ParallelPlay : List (Fiber ws extra) → List Nat → Prop
  | nil : ParallelPlay [] []
  | cons {f : Fiber ws extra} {u fs us} :
      f.delivers u → ParallelPlay fs us → ParallelPlay (f :: fs) (u :: us)

theorem collect (fs : List (Fiber ws extra)) (k : Nat)
    (large : fs.length * (extremal ws 0 + extra) + extremal ws k <
      (fs.map Fiber.mass).sum + extremal ws 0) :
    ∃ us, ParallelPlay fs us ∧ k < us.sum := by
  have aux (xs : List (Fiber ws extra)) :
      ∃ us, ParallelPlay xs us ∧ xs.length = us.length ∧
        (xs.map Fiber.mass).sum ≤ fiberCost ws extra us := by
    induction xs with
    | nil => exact ⟨[], .nil, rfl, Nat.le_refl _⟩
    | cons f tail ih =>
      obtain ⟨us,h,l,c⟩ := ih
      obtain ⟨u,p,b⟩ := f.paid
      exact ⟨u :: us, .cons p h, congrArg Nat.succ l, Nat.add_le_add b c⟩
  obtain ⟨us,h,l,c⟩ := aux fs
  refine ⟨us,h,?_⟩
  rw [l] at large
  have := fiber_bound ws extra us
  by_cases small : us.sum ≤ k
  · have := growth ws small
    omega
  omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- A clique can use a pair at any non-root position. -/
theorem clique_collect (root : Fiber ws extra) (others : List (Fiber ws extra))
    (large : extremal ws 0 + extra + others.length * (extremal ws 1 + extra) <
      root.mass + (others.map Fiber.mass).sum) :
    (∃ u, root.delivers u ∧ 0 < u) ∨
    (∃ f ∈ others, ∃ u, f.delivers u ∧ 1 < u) := by
  obtain ⟨u,p,b⟩ := root.paid
  cases u with
  | succ => exact .inl ⟨_,p,by omega⟩
  | zero =>
    right
    have h : others.length * (extremal ws 1 + extra) < (others.map Fiber.mass).sum := by
      omega
    clear large
    induction others with
    | nil => simp at h
    | cons f tail ih =>
      obtain ⟨v,q,c⟩ := f.paid
      by_cases enough : 1 < v
      · exact ⟨f, by simp, v,q,enough⟩
      have := growth ws (a := v) (b := 1) (by omega)
      simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons] at h
      obtain ⟨g,m,r⟩ := ih (by omega)
      exact ⟨g, List.mem_cons_of_mem _ m, r⟩

end Pebbling.Layer

namespace Pebbling.Layer

/-- Paid deliveries can always be paired off toward a universal target. -/
theorem pair_collect (fs : List (Fiber ws extra)) :
    ∃ us, ParallelPlay fs us ∧
      (fs.map Fiber.mass).sum ≤ fiberCost (1 :: ws) extra (us.map (· / 2)) := by
  induction fs with
  | nil => exact ⟨[], .nil, Nat.le_refl _⟩
  | cons f tail ih =>
    obtain ⟨us,p,b⟩ := ih
    obtain ⟨u,q,c⟩ := f.paid
    refine ⟨u :: us, .cons q p, Nat.add_le_add ?_ b⟩
    have := growth ws (a := u) (b := 2*(u/2)+1) (by omega)
    change f.mass ≤ extremal (1 :: ws) (u/2) + extra
    rw [extremal]
    omega

theorem pair_cost (ws : List Nat) (k : Nat) :
    extremal (1 :: ws) k = extremal ws (2*k+1) := by
  have := growth ws (a := k) (b := 2*k+1) (by omega)
  rw [extremal]
  omega

/-- Moving the entire root budget to an already odd pile never loses mass. -/
theorem absorb_root (ws : List Nat) (u s : Nat) :
    extremal ws u + extremal ws (2*s+1) ≤
      extremal ws 0 + extremal ws (2*(u+s)+1) := by
  have := concentrate ws u (2*s+1)
  have := growth ws (a := u+(2*s+1)) (b := 2*(u+s)+1) (by omega)
  omega

theorem universal_collect (root : Fiber ws extra) (others : List (Fiber ws extra))
    (k : Nat)
    (large : extremal ws 0 + extra + others.length * (extremal ws 1 + extra) +
      extremal ws (2*k+1) <
      root.mass + (others.map Fiber.mass).sum + extremal ws 1) :
    ∃ u us, root.delivers u ∧ ParallelPlay others us ∧ k < u + pairs us := by
  obtain ⟨u,p,b⟩ := root.paid
  obtain ⟨us,q,c⟩ := pair_collect others
  refine ⟨u,us,p,q,?_⟩
  have len : others.length = us.length := by
    clear large c
    induction q <;> simp_all
  have eq : pairs us = (us.map (· / 2)).sum := by
    clear large len c q
    induction us <;> simp_all [pairs]
  have h := fiber_bound (1 :: ws) extra (us.map (· / 2))
  rw [List.length_map, ← len, ← eq, pair_cost, pair_cost, show 2*0+1 = 1 from rfl] at h
  by_cases small : u + pairs us ≤ k
  · have := absorb_root ws u (pairs us)
    have := growth ws (a := 2*(u+pairs us)+1) (b := 2*k+1) (by omega)
    omega
  omega

/-- One odd pile carries the whole pair budget. -/
theorem universal_sharp (ws : List Nat) (extra n k : Nat) :
    ∃ us : List Nat, us.length = n+1 ∧ pairs us = k ∧
      fiberCost ws extra us = n * (extremal ws 1 + extra) +
        (extremal ws (2*k+1) + extra) := by
  refine ⟨(2*k+1) :: List.replicate n 1, by simp, ?_, ?_⟩
  · have z : pairs (List.replicate n 1) = 0 := by
      induction n <;> simp_all [List.replicate_succ, pairs]
    rw [pairs, z]
    omega
  · have z : fiberCost ws extra (List.replicate n 1) =
        n * (extremal ws 1 + extra) := by
      induction n <;> simp_all [fiberCost, List.replicate_succ, Nat.succ_mul, Nat.add_comm]
    unfold fiberCost at *
    simp only [List.map_cons, List.sum_cons, z]
    omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- Even allowing all edges among neighbors and backward moves, direct
    collection attains the largest possible root pile. -/
theorem universal_iff (us : List Nat) (u q : Nat) :
    (∃ r v, Play [us, [u]] (r ++ [[v]]) ∧ q ≤ v) ↔ q ≤ u + pairs us := by
  have h := play_threshold [] (by simp) us u q
  simp only [List.nil_append, required] at h
  rw [h]
  omega

theorem universal_play (root : Fiber ws extra) (others : List (Fiber ws extra))
    (k : Nat)
    (large : extremal ws 0 + extra + others.length * (extremal ws 1 + extra) +
      extremal ws (2*k+1) <
      root.mass + (others.map Fiber.mass).sum + extremal ws 1) :
    ∃ u us r v, root.delivers u ∧ ParallelPlay others us ∧
      Play [us, [u]] (r ++ [[v]]) ∧ k < v := by
  obtain ⟨u,us,p,h,b⟩ := universal_collect root others k large
  obtain ⟨r,v,m,l⟩ := (universal_iff us u (k+1)).mpr b
  exact ⟨u,us,r,v,p,h,m,l⟩

theorem universal_obstruction (ws : List Nat) (extra n k : Nat) :
    ∃ us : List Nat, us.length = n+1 ∧
      fiberCost ws extra us = n * (extremal ws 1 + extra) +
        (extremal ws (2*k+1) + extra) ∧
      ∀ r v, Play [us, [0]] (r ++ [[v]]) → v ≤ k := by
  obtain ⟨us,l,p,c⟩ := universal_sharp ws extra n k
  refine ⟨us,l,c,?_⟩
  intro r v m
  have := (universal_iff us 0 v).mp ⟨r,v,m,Nat.le_refl _⟩
  omega

/-- Discrete convexity survives both branches of the layer recurrence. -/
theorem convex_cost (ws : List Nat) (k : Nat) :
    2 * extremal ws (k+1) ≤ extremal ws k + extremal ws (k+2) := by
  induction ws generalizing k with
  | nil => simp only [extremal]; omega
  | cons w ws ih =>
    have := ih k
    have a := ih (2*k+1)
    have b := ih (2*k+1+1)
    rw [show 2*k+1+1+1 = 2*k+1+2 by omega,
        show 2*k+1+1+2 = 2*k+1+2+1 by omega] at b
    have c := ih (2*k+1+2)
    simp only [extremal]
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,
        show 2*(k+2)+1 = 2*k+1+2+2 by omega]
    omega

/-- Shifting a fixed block of output to a larger starting pile pays
    at least as much additional mass. -/
theorem block_gain (ws : List Nat) (a b d : Nat) (h : a ≤ b) :
    extremal ws (a+d) + extremal ws b ≤
      extremal ws a + extremal ws (b+d) := by
  have unit (i j : Nat) (le : i ≤ j) :
      extremal ws (i+1) + extremal ws j ≤
        extremal ws i + extremal ws (j+1) := by
    induction j with
    | zero => have : i = 0 := by omega
              rw [this, Nat.add_comm] <;> omega
    | succ j ih =>
      by_cases hj : i ≤ j
      · have := ih hj
        have cv := convex_cost ws j
        rw [show j+2 = j+1+1 by omega] at cv
        omega
      · have : i = j+1 := by omega
        rw [this, Nat.add_comm] <;> omega
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc b d 1]
    have := unit (a+d) (b+d) (by omega)
    omega

/-- A deeper branch absorbs a shallower branch's budget.
    Scales s and t represent powers of two minus one. -/
theorem branch_merge (ws : List Nat) (s t x y : Nat) (h : s ≤ t) :
    extremal ws (s + (s+1)*x) + extremal ws (t + (t+1)*y) ≤
      extremal ws s + extremal ws (t + (t+1)*(x+y)) := by
  have shift := block_gain ws s (t + (t+1)*y) ((s+1)*x) (by omega)
  have le : (s+1)*x <= (t+1)*x := Nat.mul_le_mul_right x (Nat.succ_le_succ h)
  rw [Nat.mul_add]
  have := growth ws (a := t + (t+1)*y + (s+1)*x)
    (b := t + ((t+1)*x + (t+1)*y)) (by omega)
  omega

/-- A graft attaches the second tree as one more child of the first root. -/
inductive Tree where
  | single
  | graft (trunk child : Tree)

namespace Tree

def scale : Tree → Nat
  | single => 0
  | graft a b => max a.scale (2*b.scale+1)

def gain (ws : List Nat) (s k : Nat) :=
  extremal ws (s + (s+1)*k) - extremal ws s

def base (ws : List Nat) (extra : Nat) : Tree → Nat
  | single => extremal ws 0 + extra
  | graft a b => base ws extra a + (base ws extra b + gain ws b.scale 1)

def bound (ws : List Nat) (extra : Nat) (t : Tree) (k : Nat) :=
  base ws extra t + gain ws t.scale k

/-- Total cost of a cap assignment and its postorder delivery. -/
inductive Assignment (ws : List Nat) (extra : Nat) : Tree → Nat → Nat → Prop
  | single (x) : Assignment ws extra .single (extremal ws x + extra) x
  | graft {a b m n x y} : Assignment ws extra a m x → Assignment ws extra b n y →
      Assignment ws extra (.graft a b) (m+n) (x+y/2)

variable (ws : List Nat) (extra : Nat)

private theorem increase (s k : Nat) :
    extremal ws s ≤ extremal ws (s + (s+1)*k) := by
  have := growth ws (Nat.le_add_right s ((s+1)*k))
  omega

private theorem merge (s t x y : Nat) :
    gain ws s x + gain ws t y ≤ gain ws (max s t) (x+y) := by
  unfold gain
  have := increase ws s x
  have ht := increase ws t y
  rcases Nat.le_total s t with h | h
  · rw [Nat.max_eq_right h]
    have := branch_merge ws s t x y h
    omega
  · rw [Nat.max_eq_left h, Nat.add_comm x y]
    have := branch_merge ws t s y x h
    omega

private theorem lift_gain (s j : Nat) :
    gain ws s (2*j+1) = gain ws s 1 + gain ws (2*s+1) j := by
  have := increase ws s 1
  have h := increase ws (2*s+1) j
  unfold gain
  rw [show s+(s+1)*(2*j+1) = 2*s+1+(2*s+1+1)*j by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one, Nat.one_mul]
        rw [Nat.mul_comm s (2*j), Nat.mul_assoc 2 j s, Nat.mul_comm j s]
        omega]
  rw [show s+(s+1)*1 = 2*s+1 by omega] at *
  omega

private theorem split_bound (a b : Tree) (x j : Nat) :
    bound ws extra a x + bound ws extra b (2*j+1) =
    base ws extra (.graft a b) + (gain ws a.scale x + gain ws (2*b.scale+1) j) := by
  unfold bound
  rw [base, lift_gain]
  omega

private theorem singleton (k : Nat) :
    bound ws extra .single k = extremal ws k + extra := by
  have := increase ws 0 k
  simp [bound, base, gain, scale] at *
  omega

theorem upper {t : Tree} {m d : Nat} (p : Assignment ws extra t m d)
    (k : Nat) (h : d ≤ k) : m ≤ bound ws extra t k := by
  induction p generalizing k with
  | single x =>
    rw [singleton]
    have := growth ws h
    omega
  | @graft a b m n x y _ _ ia ib =>
    let j := k-x
    have u := Nat.add_le_add (ia x (Nat.le_refl _)) (ib (2*j+1) (by unfold j; omega))
    rw [split_bound] at u
    have v := merge ws a.scale (2*b.scale+1) x j
    rw [show x+j = k by unfold j; omega] at v
    unfold bound
    rw [scale]
    omega

theorem sharp (t : Tree) (k : Nat) :
    Assignment ws extra t (bound ws extra t k) k := by
  induction t generalizing k with
  | single => rw [singleton]; exact .single k
  | graft a b ia ib =>
    have make (x j : Nat) := Assignment.graft (ia x) (ib (2*j+1))
    rcases Nat.le_total a.scale (2*b.scale+1) with h | h
    · have p := make 0 k
      rw [split_bound, show 0+(2*k+1)/2 = k by omega] at p
      unfold bound
      rw [scale, Nat.max_eq_right h]
      simpa [gain] using p
    · have p := make k 0
      rw [split_bound] at p
      unfold bound
      rw [scale, Nat.max_eq_left h]
      simpa [gain] using p

end Tree

end Pebbling.Layer

namespace Pebbling.Layer.Mixed

def Convex (f : Nat → Nat) : Prop :=
  ∀ i, 2 * f (i+1) ≤ f i + f (i+2)

private theorem stride {f : Nat → Nat} (h : Convex f) :
    Convex (fun i => f (2*i+1)) := by
  intro i
  have a := h (2*i+1)
  have b := h (2*i+1+1)
  have c := h (2*i+1+2)
  rw [show 2*i+1+1+1 = 2*i+1+2 by omega,
      show 2*i+1+1+2 = 2*i+1+2+1 by omega] at b
  change 2 * f (2*(i+1)+1) ≤ f (2*i+1) + f (2*(i+2)+1)
  rw [show 2*(i+1)+1 = 2*i+1+2 by omega,
      show 2*(i+2)+1 = 2*i+1+2+2 by omega]
  omega

-- Once moving one unit to the left pays off, every subsequent move pays off.
private theorem finishLeft {f g : Nat → Nat} (hf : Convex f) (hg : Convex g)
    (x j : Nat) (h : f x + g (j+1) ≤ f (x+1) + g j) :
    f (x+1) + g j ≤ f (x+1+j) + g 0 := by
  induction j generalizing x with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have a := hf x
    have b := hg j
    rw [show x+2 = x+1+1 by rfl] at a
    rw [show j+2 = j+1+1 by rfl] at b
    have c := ih (x+1) (by omega)
    rw [show x+1+j.succ = x+1+1+j by omega]
    omega

theorem endpoint {f g : Nat → Nat} (hf : Convex f) (hg : Convex g)
    (x j : Nat) :
    f x + g j ≤ max (f (x+j) + g 0) (f 0 + g (x+j)) := by
  induction x generalizing j with
  | zero => rw [Nat.zero_add]; exact Nat.le_max_right _ _
  | succ x ih =>
    rcases Nat.le_total (f x + g (j+1)) (f (x+1) + g j) with h | h
    · have := finishLeft hf hg x j h
      omega
    · have a := ih (j+1)
      rw [show x.succ+j = x+(j+1) by omega]
      omega

inductive T where
  | single (widths : List Nat) (extra : Nat)
  | graft (a b : T)

def cost : T → Nat → Nat
  | .single ws e, k => extremal ws k + e
  | .graft a b, k => max (cost a k + cost b 1) (cost a 0 + cost b (2*k+1))

theorem convex (t : T) : Convex (cost t) := by
  induction t with
  | single ws e =>
    intro k
    have := convex_cost ws k
    simp only [cost]
    omega
  | graft a b ia ib =>
    intro k
    have u := ia k
    have v := stride ib k
    dsimp only at v
    simp only [cost]
    omega

theorem mono (t : T) {x y : Nat} (h : x ≤ y) : cost t x ≤ cost t y := by
  induction t generalizing x y with
  | single ws e =>
    have := growth ws h
    simp only [cost]
    omega
  | graft a b ia ib =>
    have u := ia h
    have v := ib (x := 2*x+1) (y := 2*y+1) (by omega)
    simp only [cost]
    omega

inductive Plan : T → Nat → Nat → Prop where
  | single (ws e k) : Plan (.single ws e) (extremal ws k + e) k
  | graft {a b m n x y} : Plan a m x → Plan b n y →
      Plan (.graft a b) (m+n) (x+y/2)

theorem upper {t m d} (p : Plan t m d) : m ≤ cost t d := by
  induction p with
  | single => simp [cost]
  | @graft a b m n x y _ _ ia ib =>
    have u := mono b (x := y) (y := 2*(y/2)+1) (by omega)
    have v := endpoint (convex a) (stride (convex b)) x (y/2)
    simp only [cost, Nat.mul_zero, Nat.zero_add] at *
    omega

theorem sharp (t : T) (k : Nat) : Plan t (cost t k) k := by
  induction t generalizing k with
  | single ws e => exact .single ws e k
  | graft a b ia ib =>
    rw [cost]
    rcases Nat.le_total (cost a k + cost b 1) (cost a 0 + cost b (2*k+1)) with h | h
    · rw [Nat.max_eq_right h]
      have p := Plan.graft (ia 0) (ib (2*k+1))
      rwa [show 0+(2*k+1)/2 = k by omega] at p
    · rw [Nat.max_eq_left h]
      exact .graft (ia k) (ib 1)

theorem maximum (t : T) (k : Nat) :
    Plan t (cost t k) k ∧ ∀ m d, Plan t m d → d ≤ k → m ≤ cost t k :=
  ⟨sharp t k, fun _ _ p h => Nat.le_trans (upper p) (mono t h)⟩

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- A global slope bound, attained forever from budget f 0 onward. -/
structure Tail (f : Nat → Nat) (s : Nat) : Prop where
  lower : ∀ k, s*k ≤ f k
  step : ∀ k, f (k+1) ≤ f k + s
  stable : ∀ k, f 0 ≤ k → f (k+1) = f k + s

namespace Tail
variable {f g : Nat → Nat} {s r : Nat}

theorem bound (h : Tail f s) (k : Nat) : f k ≤ s*k + f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ]
    have := h.step k
    omega

theorem shift (h : Tail f s) (c : Nat) : Tail (fun k => f k + c) s := by
  constructor
  · intro k; exact Nat.le_trans (h.lower k) (Nat.le_add_right _ _)
  · intro k; have := h.step k; omega
  · intro k hk; rw [h.stable k (by omega)]; omega

theorem odd (h : Tail f s) (hmono : f 0 ≤ f 1) : Tail (fun k => f (2*k+1)) (2*s) := by
  constructor
  · intro k
    have a := h.lower (2*k+1)
    rw [Nat.mul_succ, Nat.mul_left_comm s 2] at a
    rw [Nat.mul_assoc]
    omega
  · intro k
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    have := h.step (2*k+1)
    have := h.step (2*k+1+1)
    omega
  · intro k hk
    change f 1 ≤ k at hk
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,
        h.stable (2*k+1+1) (by omega), h.stable (2*k+1) (by omega)]
    omega

private theorem wins (a : Tail f s) (b : Tail g r) (lt : r < s)
    (k : Nat) (hk : g 0 ≤ k) : g k ≤ f k := by
  have u := Nat.mul_le_mul_right k lt
  rw [Nat.succ_mul] at u
  have := a.lower k
  have := b.bound k
  omega

theorem join (a : Tail f s) (b : Tail g r) :
    Tail (fun k => max (f k) (g k)) (max s r) := by
  constructor
  · intro k
    have := a.lower k
    have := b.lower k
    rcases Nat.le_total s r with e | e
    · rw [Nat.max_eq_right e]; omega
    · rw [Nat.max_eq_left e]; omega
  · intro k; have := a.step k; have := b.step k; omega
  · intro k hk
    rw [a.stable k (by omega), b.stable k (by omega)]
    by_cases e : r < s
    · have := wins a b e k (by omega); omega
    by_cases d : s < r
    · have := wins b a d k (by omega); omega
    omega
end Tail

def slope : T → Nat
  | .single ws _ => 2^ws.length * 2
  | .graft a b => max (slope a) (2 * slope b)

private theorem localTail (ws : List Nat) : Tail (extremal ws) (2^ws.length * 2) := by
  induction ws with
  | nil =>
    constructor <;> intros <;> simp [extremal] <;> omega
  | cons w ws ih =>
    have h := (ih.shift w).join (ih.odd (by have := growth ws (Nat.zero_le 1); omega))
    rw [Nat.max_eq_right (by omega : 2^ws.length * 2 ≤ 2*(2^ws.length * 2))] at h
    simpa only [List.length_cons, Nat.pow_succ, Nat.mul_assoc,
      Nat.mul_left_comm 2 (2^ws.length), Nat.add_comm w, extremal] using h

theorem costTail (t : T) : Tail (cost t) (slope t) := by
  induction t with
  | single ws e => exact (localTail ws).shift e
  | graft a b ia ib =>
    have h := (ia.shift (cost b 1)).join ((ib.odd (mono b (Nat.zero_le 1))).shift (cost a 0))
    simpa only [cost, slope, Nat.add_comm (cost a 0)] using h

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- Second-phase board. The left subtree retains the root of a graft. -/
inductive Board where
  | single (ws : List Nat) (extra count : Nat)
  | graft (left right : Board)

namespace Board

def root : Board → Nat
  | .single _ _ x => x
  | .graft a _ => a.root

def delivery : Board → Nat
  | .single _ _ x => x
  | .graft a b => a.delivery + b.delivery / 2

def put : Board → Nat → Board
  | .single ws e _, x => .single ws e x
  | .graft a b, x => .graft (a.put x) b

theorem root_le (a : Board) : a.root ≤ a.delivery := by
  induction a with
  | single => exact Nat.le_refl _
  | graft a b ha _ => exact Nat.le_trans ha (Nat.le_add_right _ _)

@[simp] theorem root_put (a : Board) (x) : (a.put x).root = x := by
  induction a <;> simp_all [put, root]

theorem delivery_put (a : Board) (x) :
    (a.put x).delivery + a.root = a.delivery + x := by
  induction a <;> simp only [put, delivery, root] <;> omega

inductive Step : Board → Board → Prop where
  | left {a a'} (b) : Step a a' → Step (.graft a b) (.graft a' b)
  | right (a) {b b'} : Step b b' → Step (.graft a b) (.graft a b')
  | up (a b : Board) : 2 ≤ b.root →
      Step (.graft a b) (.graft (a.put (a.root+1)) (b.put (b.root-2)))
  | down (a b : Board) : 2 ≤ a.root →
      Step (.graft a b) (.graft (a.put (a.root-2)) (b.put (b.root+1)))

theorem Step.bound {a b} (h : Step a b) : b.delivery ≤ a.delivery := by
  induction h with
  | left | right => simp only [delivery]; omega
  | up a b _ =>
    simp only [delivery]
    have := a.delivery_put (a.root+1)
    have := b.delivery_put (b.root-2)
    omega
  | down a b _ =>
    simp only [delivery]
    have := a.delivery_put (a.root-2)
    have := b.delivery_put (b.root+1)
    omega

inductive Run : Board → Board → Prop where
  | refl (a) : Run a a
  | step {a b} : Step a b → Run a b
  | trans {a b c} : Run a b → Run b c → Run a c

theorem Run.bound {a b} (h : Run a b) : b.delivery ≤ a.delivery := by
  induction h with
  | refl => exact Nat.le_refl _
  | step s => exact s.bound
  | trans _ _ l r => exact Nat.le_trans r l

theorem Run.left {a a'} (h : Run a a') (b) : Run (.graft a b) (.graft a' b) := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (.left b s)
  | trans _ _ l r => exact .trans l r

theorem Run.right {b b'} (h : Run b b') (a) : Run (.graft a b) (.graft a b') := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (.right a s)
  | trans _ _ l r => exact .trans l r

private theorem drain (n : Nat) (a b : Board) (h : 2*n ≤ b.root) :
    ∃ c, Run (.graft a b) c ∧ c.root = a.root + n := by
  induction n generalizing a b with
  | zero => exact ⟨_, .refl _, rfl⟩
  | succ n ih =>
    obtain ⟨c, p, e⟩ := ih (a.put (a.root+1)) (b.put (b.root-2)) (by simp; omega)
    refine ⟨c, .trans (.step (.up a b (by omega))) p, ?_⟩
    rw [root_put] at e
    omega

theorem attain (a : Board) : ∃ c, Run a c ∧ c.root = a.delivery := by
  induction a with
  | single => exact ⟨_, .refl _, rfl⟩
  | graft a b ha hb =>
    obtain ⟨u, p, hu⟩ := ha
    obtain ⟨v, q, hv⟩ := hb
    obtain ⟨c, r, hc⟩ := drain (b.delivery / 2) u v (by omega)
    exact ⟨c, (p.left b).trans ((q.right u).trans r), by rw [hc, hu, delivery]⟩

theorem reachable (a : Board) (q : Nat) :
    (∃ c, Run a c ∧ q ≤ c.root) ↔ q ≤ a.delivery := by
  constructor
  · rintro ⟨c, p, h⟩
    exact Nat.le_trans h (Nat.le_trans c.root_le p.bound)
  · intro h
    obtain ⟨c, p, e⟩ := a.attain
    exact ⟨c, p, e ▸ h⟩

end Board
end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- Charge each vertex the sharp fiber mass for its initial output. -/
inductive Priced : T → Board → Nat → Prop where
  | single (ws e x) : Priced (.single ws e) (.single ws e x) (extremal ws x + e)
  | graft {a b u v m n} : Priced a u m → Priced b v n →
      Priced (.graft a b) (.graft u v) (m+n)

theorem Priced.plan {t u m} (p : Priced t u m) : Plan t m u.delivery := by
  induction p with
  | single => exact .single _ _ _
  | graft _ _ l r => exact .graft l r

theorem Plan.board {t m d} (p : Plan t m d) :
    ∃ u, Priced t u m ∧ u.delivery = d := by
  induction p with
  | single => exact ⟨_, .single _ _ _, rfl⟩
  | graft _ _ l r =>
    obtain ⟨u, pu, hu⟩ := l
    obtain ⟨v, pv, hv⟩ := r
    exact ⟨_, .graft pu pv, by rw [Board.delivery, hu, hv]⟩

/-- Exact greatest charge among boards losing quota k+1 under arbitrary moves. -/
theorem losing_maximum (t : T) (k : Nat) :
    (∃ u, Priced t u (cost t k) ∧ ∀ v, Board.Run u v → v.root ≤ k) ∧
    (∀ u m, Priced t u m → cost t k < m →
      ∃ v, Board.Run u v ∧ k+1 ≤ v.root) := by
  constructor
  · obtain ⟨u, p, h⟩ := (sharp t k).board
    exact ⟨u, p, fun v r => Nat.le_trans v.root_le (Nat.le_trans r.bound (by omega))⟩
  · intro u m p h
    apply (u.reachable _).mpr
    by_cases e : u.delivery ≤ k
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (upper p.plan) (mono t e)) h)
    · omega

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- Concrete fibers, with internal rows listed from the target outwards. -/
inductive Input : T → Nat → Type where
  | single (r : Rows) (xs : List Nat) (z e : Nat) (len : xs.length = e+1)
      (valid : [] ∉ r) :
      Input (.single (r.map List.length) e) (xs.sum + stock r 0 + z)
  | graft {a b m n} : Input a m → Input b n → Input (.graft a b) (m+n)

def Harvest : {t : T} → {m : Nat} → Input t m → Board → Prop
  | _, _, .single r xs z e _ _, v =>
    ∃ rows u, Play (xs :: (r.reverse ++ [[z]])) (rows ++ [[u]]) ∧
      v = .single (r.map List.length) e u
  | _, _, .graft x y, v =>
    ∃ a b, Harvest x a ∧ Harvest y b ∧ v = .graft a b

private theorem cover (r : Rows) (xs : List Nat) (z e : Nat)
    (len : xs.length = e+1) (valid : [] ∉ r) (k : Nat)
    (enough : xs.sum + stock r 0 + z ≤ extremal (r.map List.length) k + e) :
    ∃ rows u, Play (xs :: (r.reverse ++ [[z]])) (rows ++ [[u]]) ∧
      xs.sum + stock r 0 + z ≤ extremal (r.map List.length) u + e := by
  induction k with
  | zero =>
    have := growth (r.map List.length) (Nat.zero_le z)
    exact ⟨xs :: r.reverse, z, .stop _, by omega⟩
  | succ k ih =>
    by_cases h : xs.sum + stock r 0 + z ≤ extremal (r.map List.length) k + e
    · exact ih h
    obtain ⟨rows,u,p,hu⟩ := wide_quota_play valid xs z k (by omega)
    have := growth (r.map List.length) (show k+1 ≤ u from hu)
    exact ⟨rows,u,p,by omega⟩

theorem Input.covered {t m} (x : Input t m) :
    ∃ u n, Harvest x u ∧ Priced t u n ∧ m ≤ n := by
  induction x with
  | single r xs z e len valid =>
    have := growth (r.map List.length) (Nat.zero_le (xs.sum + stock r 0 + z))
    obtain ⟨_,u,p,h⟩ := cover r xs z e len valid (xs.sum + stock r 0 + z) (by omega)
    exact ⟨_,_,⟨_,u,p,rfl⟩,.single _ _ _,h⟩
  | graft _ _ l r =>
    obtain ⟨_,_,p,q,h⟩ := l
    obtain ⟨_,_,s,w,g⟩ := r
    exact ⟨_,_,⟨_,_,p,s,rfl⟩,.graft q w,Nat.add_le_add h g⟩

def Valid : T → Prop
  | .single ws _ => 0 ∉ ws
  | .graft a b => Valid a ∧ Valid b

theorem Priced.obstruction {t u m} (p : Priced t u m) (ok : Valid t) :
    ∃ x : Input t m, ∀ v, Harvest x v → v.delivery ≤ u.delivery := by
  induction p with
  | single ws e k =>
    obtain ⟨r,xs,l,len,h,b⟩ := wide_quota_obstruction ws e k
    subst ws
    have valid : [] ∉ r := fun a => ok (List.mem_map.mpr ⟨[],a,rfl⟩)
    rw [← h]
    refine ⟨.single r xs 0 e len valid, ?_⟩
    rintro v ⟨_,_,play,rfl⟩
    exact b _ _ play
  | graft _ _ l r =>
    obtain ⟨x,hx⟩ := l ok.1
    obtain ⟨y,hy⟩ := r ok.2
    refine ⟨.graft x y, ?_⟩
    rintro v ⟨_,_,a,b,rfl⟩
    have := hx _ a
    have := hy _ b
    simp only [Board.delivery]
    omega

def Wins {t m} (x : Input t m) (q : Nat) : Prop :=
  ∃ u v, Harvest x u ∧ Board.Run u v ∧ q ≤ v.root

theorem two_phase_maximum (t : T) (ok : Valid t) (k : Nat) :
    (∃ x : Input t (cost t k), ¬ Wins x (k+1)) ∧
    (∀ m, cost t k < m → ∀ x : Input t m, Wins x (k+1)) := by
  constructor
  · obtain ⟨u,p,h⟩ := (sharp t k).board
    obtain ⟨x,b⟩ := p.obstruction ok
    refine ⟨x, ?_⟩
    rintro ⟨v,w,a,r,g⟩
    have := b v a
    have := r.bound
    have := w.root_le
    omega
  · intro m large x
    obtain ⟨u,n,a,p,h⟩ := x.covered
    obtain ⟨v,r,g⟩ := (losing_maximum t k).2 u n p (by omega)
    exact ⟨u,v,a,r,g⟩

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- Keep residual rows available after every tree transfer. -/
inductive Position where
  | pile (rows : Rows) (target : Nat)
  | graft (a b : Position)

def start : {t : T} → {m : Nat} → Input t m → Position
  | _, _, .single r xs z _ _ _ => .pile (xs :: r.reverse) z
  | _, _, .graft x y => .graft (start x) (start y)

namespace Position

def root : Position → Nat
  | .pile _ z => z
  | .graft a _ => a.root

def put : Position → Nat → Position
  | .pile r _, z => .pile r z
  | .graft a b, z => .graft (a.put z) b

def value : Position → Nat
  | .pile r z => potential (r ++ [[z]]) 0
  | .graft a b => a.value + b.value / 2

private theorem offset (r : Rows) (z b : Nat) :
    potential (r ++ [[z]]) b = potential (r ++ [[0]]) b + z := by
  induction r generalizing b with
  | nil => simp [potential, Nat.add_comm]
  | cons x xs ih =>
    cases xs <;> simp only [List.cons_append, List.nil_append, potential, List.sum_cons, List.sum_nil] at *
    · omega
    · exact ih _

theorem root_le (a : Position) : a.root ≤ a.value := by
  induction a with
  | pile r z => rw [root, value, offset]; omega
  | graft => simp only [root, value]; omega

@[simp] theorem root_put (a : Position) (z) : (a.put z).root = z := by
  induction a <;> simp_all [root, put]

theorem value_put (a : Position) (z) :
    (a.put z).value + a.root = a.value + z := by
  induction a with
  | pile r x => rw [put, value, value, root, offset r z, offset r x]; omega
  | graft => simp only [put, value, root]; omega

inductive Run : Position → Position → Prop where
  | inside {r s : Rows} {x y : Nat} :
      Play (r ++ [[x]]) (s ++ [[y]]) → Run (.pile r x) (.pile s y)
  | left {a c} (b) : Run a c → Run (.graft a b) (.graft c b)
  | right (a) {b c} : Run b c → Run (.graft a b) (.graft a c)
  | up (a b : Position) : 2 ≤ b.root →
      Run (.graft a b) (.graft (a.put (a.root+1)) (b.put (b.root-2)))
  | down (a b : Position) : 2 ≤ a.root →
      Run (.graft a b) (.graft (a.put (a.root-2)) (b.put (b.root+1)))
  | trans {a b c} : Run a b → Run b c → Run a c

theorem Run.bound {a b} (p : Run a b) : b.value ≤ a.value := by
  induction p with
  | inside h => exact play_bound h 0
  | left | right => simp only [value]; omega
  | up a b _ =>
    rw [value, value]
    have := a.value_put (a.root+1)
    have := b.value_put (b.root-2)
    omega
  | down a b _ =>
    rw [value, value]
    have := a.value_put (a.root-2)
    have := b.value_put (b.root+1)
    omega
  | trans => omega

private theorem drain (n : Nat) (a b : Position) (h : 2*n ≤ b.root) :
    ∃ c, Run (.graft a b) c ∧ c.root = a.root + n := by
  induction n generalizing a b with
  | zero =>
    have refl (x : Position) : Run x x := by
      induction x with
      | pile => exact .inside (.stop _)
      | graft a b l _ => exact .left b l
    exact ⟨_, refl _, rfl⟩
  | succ n ih =>
    obtain ⟨c,p,e⟩ := ih (a.put (a.root+1)) (b.put (b.root-2)) (by simp; omega)
    exact ⟨c,.trans (.up a b (by omega)) p,by rw [root_put] at e; omega⟩

end Position

theorem optimal {t m} (x : Input t m) :
    (∃ u, Harvest x u ∧ (start x).value ≤ u.delivery) ∧
    (∃ y, Position.Run (start x) y ∧ (start x).value ≤ y.root) := by
  induction x with
  | single r xs z e len valid =>
    let q := potential ((xs :: r.reverse) ++ [[z]]) 0
    have h : required r.reverse (q-z) ≤ pairs xs := by
      rw [← potential_threshold]
      unfold q
      cases r.reverse <;> simp [potential, capacity]
    obtain ⟨s,u,p,g⟩ := (play_threshold r.reverse (by simpa using valid) xs z q).mpr h
    exact ⟨⟨_,⟨s,u,p,rfl⟩,g⟩,⟨_,.inside p,g⟩⟩
  | graft x y l r =>
    obtain ⟨⟨a,p,h⟩,⟨c,s,i⟩⟩ := l
    obtain ⟨⟨b,q,g⟩,⟨d,w,j⟩⟩ := r
    obtain ⟨v,f,k⟩ := Position.drain (d.root/2) c d (by omega)
    refine ⟨⟨_,⟨a,b,p,q,rfl⟩,?_⟩,⟨v,.trans (.left _ s) (.trans (.right _ w) f),?_⟩⟩
    · simp only [start, Position.value, Board.delivery]; omega
    · simp only [start, Position.value]; omega

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

theorem harvest_le {t m} (x : Input t m) (u : Board) (h : Harvest x u) :
    u.delivery ≤ (start x).value := by
  induction x generalizing u with
  | single r xs z e len valid =>
    obtain ⟨s,v,p,rfl⟩ := h
    exact Nat.le_trans (Position.root_le (.pile s v)) (play_bound p 0)
  | graft x y l r =>
    obtain ⟨a,b,p,q,rfl⟩ := h
    have := l a p
    have := r b q
    simp only [Board.delivery, start, Position.value]
    omega

def Interleaved {t m} (x : Input t m) (q : Nat) : Prop :=
  ∃ y, Position.Run (start x) y ∧ q ≤ y.root

theorem interleaved_iff {t m} (x : Input t m) (q : Nat) :
    Interleaved x q ↔ q ≤ (start x).value := by
  constructor
  · rintro ⟨y,p,h⟩
    exact Nat.le_trans h (Nat.le_trans y.root_le p.bound)
  · intro h
    obtain ⟨y,p,g⟩ := (optimal x).2
    exact ⟨y,p,Nat.le_trans h g⟩

theorem normalize {t m} (x : Input t m) (q : Nat) :
    Interleaved x q ↔ Wins x q := by
  rw [interleaved_iff]
  constructor
  · intro h
    obtain ⟨u,p,g⟩ := (optimal x).1
    obtain ⟨v,r,k⟩ := (Board.reachable u q).mpr (Nat.le_trans h g)
    exact ⟨u,v,p,r,k⟩
  · rintro ⟨u,v,p,r,k⟩
    exact Nat.le_trans ((Board.reachable u q).mp ⟨v,r,k⟩) (harvest_le x u p)

theorem interleaved_maximum (t : T) (ok : Valid t) (k : Nat) :
    (∃ x : Input t (cost t k), ¬ Interleaved x (k+1)) ∧
    (∀ m, cost t k < m → ∀ x : Input t m, Interleaved x (k+1)) := by
  simpa only [normalize] using two_phase_maximum t ok k

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- Least local output cap that can hide mass m. -/
def localInverse : List Nat → Nat → Nat
  | [], m => m / 2
  | w :: ws, m => min (localInverse ws (m-w)) (localInverse ws m / 2)

theorem localInverse_le (ws : List Nat) (m k : Nat) :
    localInverse ws m ≤ k ↔ m ≤ extremal ws k := by
  induction ws generalizing m k with
  | nil => simp only [localInverse, extremal]; omega
  | cons w ws ih =>
    have := ih (m-w) k
    have := ih m (2*k+1)
    simp only [localInverse, extremal]
    omega

/-- Worst guaranteed delivery for a lower bound on the initial mass. -/
def guarantee : T → Nat → Nat
  | .single ws e, m => localInverse ws (m-e)
  | .graft a b, m =>
    min (guarantee a (m-cost b 1)) (guarantee b (m-cost a 0) / 2)

theorem guarantee_le (t : T) (m k : Nat) :
    guarantee t m ≤ k ↔ m ≤ cost t k := by
  induction t generalizing m k with
  | single ws e =>
    simp only [guarantee, cost, localInverse_le]
    omega
  | graft a b l r =>
    have := l (m-cost b 1) k
    have := r (m-cost a 0) (2*k+1)
    simp only [guarantee, cost]
    omega

theorem guaranteed {t m n} (ok : Valid t) (h : m ≤ n) (x : Input t n) :
    Interleaved x (guarantee t m) := by
  cases e : guarantee t m with
  | zero => exact (interleaved_iff x 0).mpr (Nat.zero_le _)
  | succ k =>
    have : cost t k < m := by
      apply Nat.lt_of_not_ge
      intro hle
      have := (guarantee_le t m k).mpr (by omega)
      omega
    exact (interleaved_maximum t ok k).2 n (by omega) x

theorem guarantee_exact (t : T) (ok : Valid t) (m q : Nat) :
    (∀ n, m ≤ n → ∀ x : Input t n, Interleaved x q) ↔ q ≤ guarantee t m := by
  constructor
  · intro h
    obtain ⟨x,bad⟩ := (interleaved_maximum t ok (guarantee t m)).1
    have g := (interleaved_iff x q).mp
      (h _ ((guarantee_le t m _).mp (Nat.le_refl _)) x)
    rw [interleaved_iff] at bad
    omega
  · intro h n hn x
    exact (interleaved_iff x q).mpr
      (Nat.le_trans h ((interleaved_iff x _).mp (guaranteed ok hn x)))

end Pebbling.Layer.Mixed
namespace Pebbling.Layer.Mixed

private theorem trimRow (xs : List Nat) (m : Nat) (h : m ≤ xs.sum) :
    ∃ ys : List Nat, ys.length = xs.length ∧ ys.sum = m ∧ pairs ys ≤ pairs xs := by
  induction xs generalizing m with
  | nil => exact ⟨[],rfl,by simp at h; simp [h],Nat.le_refl _⟩
  | cons x xs ih =>
    rw [List.sum_cons] at h
    obtain ⟨ys,l,s,p⟩ := ih (m-x) (by omega)
    exact ⟨min m x :: ys,by simp [l],by simp only [List.sum_cons]; omega,
      by simp only [pairs]; omega⟩

private theorem trimRows (r : Rows) (m : Nat) (h : m ≤ stock r 0) :
    ∃ s : Rows, s.map List.length = r.map List.length ∧ stock s 0 = m ∧
      ∀ a b, a / 2 ≤ b / 2 → flow s a ≤ flow r b := by
  induction r generalizing m with
  | nil => exact ⟨[],rfl,by simp [stock] at *; omega,fun _ _ e => e⟩
  | cons x r ih =>
    rw [stock] at h
    obtain ⟨y,l,u,p⟩ := trimRow x (min m x.sum) (by omega)
    obtain ⟨s,d,v,f⟩ := ih (m-x.sum) (by omega)
    refine ⟨y :: s,by simp [l,d],by rw [stock]; omega,?_⟩
    intro a b e
    have stats (z : List Nat) : z.sum = 2 * pairs z + odds z := by
      induction z <;> simp only [List.sum_nil,List.sum_cons,pairs,odds] <;> omega
    have := stats x
    have := stats y
    have := f a b e
    simp only [flow,capacity]
    omega

private theorem pileValue (r : Rows) (xs : List Nat) (z : Nat) :
    (Position.pile (xs :: r.reverse) z).value = flow r (2 * pairs xs) + z := by
  have eq (q : Nat) : q ≤ (Position.pile (xs :: r.reverse) z).value ↔
      q ≤ flow r (2 * pairs xs) + z := by
    rw [Position.value, potential_threshold, required, need]
    rw [← Nat.sub_le_iff_le_add, flow_threshold]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    omega
  exact Nat.le_antisymm ((eq _).mp (Nat.le_refl _)) ((eq _).mpr (Nat.le_refl _))

theorem trim {t n} (x : Input t n) (m : Nat) (h : m ≤ n) :
    ∃ y : Input t m, (start y).value ≤ (start x).value := by
  induction x generalizing m with
  | single r xs z e len valid =>
    obtain ⟨ys,l,u,p⟩ := trimRow xs (min m xs.sum) (by omega)
    obtain ⟨s,d,v,f⟩ := trimRows r (min (m-xs.sum) (stock r 0)) (by omega)
    have ok : [] ∉ s := by
      intro mem
      have hz : 0 ∈ r.map List.length := d ▸ List.mem_map.mpr ⟨[],mem,rfl⟩
      obtain ⟨w,hw,ew⟩ := List.mem_map.mp hz
      exact valid ((List.length_eq_zero_iff.mp ew) ▸ hw)
    let w := m - xs.sum - stock r 0
    have mass : m = ys.sum + stock s 0 + w := by unfold w; omega
    simp only [start,pileValue]
    rw [mass, ← d]
    refine ⟨.single s ys w e (l.trans len) ok,?_⟩
    simp only [start,pileValue]
    have := f (2*pairs ys) (2*pairs xs) (by omega)
    unfold w
    omega
  | @graft a b i j x y left right =>
    obtain ⟨u,p⟩ := left (min m i) (by omega)
    obtain ⟨v,q⟩ := right (m-i) (by omega)
    rw [show m = min m i + (m-i) by omega]
    exact ⟨.graft u v,by simp only [start,Position.value]; omega⟩

theorem worst_delivery (t : T) (ok : Valid t) (m : Nat) :
    ∃ x : Input t m, (start x).value = guarantee t m := by
  obtain ⟨x,bad⟩ := (interleaved_maximum t ok (guarantee t m)).1
  obtain ⟨y,h⟩ := trim x m ((guarantee_le t m _).mp (Nat.le_refl _))
  have := (interleaved_iff y _).mp (guaranteed ok (Nat.le_refl m) y)
  rw [interleaved_iff] at bad
  exact ⟨y,by omega⟩

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- Exact onset criterion, including the initial plateau at delivery zero. -/
theorem inverse_tail_iff (t : T) (m : Nat) :
    (∀ n, m ≤ n → guarantee t (n + slope t) = guarantee t n + 1) ↔
    cost t 0 < m + slope t ∧
      ∀ k, m ≤ cost t k → cost t (k+1) = cost t k + slope t := by
  constructor
  · intro h
    constructor
    · have := h m (Nat.le_refl _)
      have := guarantee_le t (m + slope t) 0
      omega
    · intro k hk
      have a := h (cost t k) hk
      have b := (guarantee_le t (cost t k) k).mpr (Nat.le_refl _)
      have c := (guarantee_le t (cost t k + slope t) (k+1)).mp (by omega)
      have := (costTail t).step k
      omega
  · rintro ⟨base, stable⟩ n hn
    have test (k : Nat) :
        guarantee t (n + slope t) ≤ k+1 ↔ guarantee t n ≤ k := by
      rw [guarantee_le, guarantee_le]
      have := (costTail t).step k
      by_cases hk : m ≤ cost t k
      · rw [stable k hk]; omega
      · omega
    have upper := (test (guarantee t n)).mpr (Nat.le_refl _)
    have pos := guarantee_le t (n + slope t) 0
    have lower := (test (guarantee t (n + slope t) - 1)).mp (by omega)
    omega

/-- K is the first budget from which every increment is maximal. -/
def onset (t : T) : Nat → Nat
  | 0 => cost t 0 + 1 - slope t
  | k+1 => cost t k + 1

theorem onset_exact (t : T) (K : Nat)
    (tail : ∀ k, K ≤ k → cost t (k+1) = cost t k + slope t)
    (first : ∀ j, K = j+1 → cost t (j+1) < cost t j + slope t)
    (m : Nat) :
    (∀ n, m ≤ n → guarantee t (n + slope t) = guarantee t n + 1) ↔
      onset t K ≤ m := by
  rw [inverse_tail_iff]
  cases K with
  | zero =>
    simp only [onset]
    exact ⟨fun h => by omega, fun h => ⟨by omega, fun k _ => tail k (Nat.zero_le _)⟩⟩
  | succ j =>
    simp only [onset]
    constructor
    · rintro ⟨_, h⟩
      have := first j rfl
      by_cases e : m ≤ cost t j
      · have := h j e; omega
      · omega
    · intro h
      constructor
      · have := mono t (Nat.zero_le j); omega
      · intro k hk
        apply tail
        by_cases e : k ≤ j
        · have := mono t e; omega
        · omega

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- Moving a fixed budget interval right can only increase its cost. -/
theorem interval_compare (t : T) (i j d : Nat) (h : i ≤ j) :
    cost t (i+d) + cost t j ≤ cost t (j+d) + cost t i := by
  have step (a b : Nat) (hab : a ≤ b) :
      cost t (a+1) + cost t b ≤ cost t (b+1) + cost t a := by
    induction hab with
    | refl => omega
    | @step b _ ih =>
      change cost t (a+1) + cost t (b+1) ≤ cost t (b+2) + cost t a
      have := convex t b
      omega
  induction d with
  | zero => simp [Nat.add_comm]
  | succ d ih =>
    rw [← Nat.add_assoc i d 1, ← Nat.add_assoc j d 1]
    have := step (i+d) (j+d) (by omega)
    omega

/-- The end of the zero plateau simultaneously maximizes every window gain. -/
theorem gain_max (t : T) (n d : Nat) :
    guarantee t (n+d) - guarantee t n ≤
      guarantee t (cost t 0+d) - guarantee t (cost t 0) := by
  have z := (guarantee_le t (cost t 0) 0).mpr (Nat.le_refl _)
  let k := guarantee t n
  let r := guarantee t (cost t 0+d)
  have a := (guarantee_le t n k).mp (Nat.le_refl _)
  have b := (guarantee_le t (cost t 0+d) r).mp (Nat.le_refl _)
  have c := interval_compare t 0 k r (Nat.zero_le _)
  rw [Nat.zero_add] at c
  have := (guarantee_le t (n+d) (k+r)).mpr (by omega)
  omega

theorem window_bound (t : T) (k q : Nat) :
    cost t (k+q) ≤ cost t k + q * slope t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc k q 1]
    have := (costTail t).step (k+q)
    omega

/-- A window crossing q full periods gains q unless delayed by the initial plateau. -/
theorem gain_min_bound (t : T) (n d q : Nat) (hd : q * slope t ≤ d) :
    min (guarantee t d) q ≤ guarantee t (n+d) - guarantee t n := by
  cases e : guarantee t n with
  | zero =>
    have h := (guarantee_le t (n+d) (guarantee t (n+d))).mp (Nat.le_refl _)
    have := (guarantee_le t d (guarantee t (n+d))).mpr (by omega)
    omega
  | succ k =>
    have a := guarantee_le t n k
    have b := window_bound t k q
    have c := guarantee_le t (n+d) (k+q)
    omega

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- The first mass above a stable budget realizes the full-period quotient. -/
theorem stable_gain (t : T) (K d q : Nat)
    (tail : ∀ k, K ≤ k → cost t (k+1) = cost t k + slope t)
    (lo : q * slope t ≤ d) (hi : d < (q+1) * slope t) :
    guarantee t (cost t K + 1 + d) - guarantee t (cost t K + 1) = q := by
  have line (r : Nat) : cost t (K+r) = cost t K + r * slope t := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc K r 1, tail (K+r) (by omega), ih, Nat.succ_mul,
          Nat.add_assoc]
  have a := guarantee_le t (cost t K + 1) K
  have b := guarantee_le t (cost t K + 1) (K+1)
  rw [tail K (Nat.le_refl _)] at b
  have c := guarantee_le t (cost t K + 1 + d) (K+q)
  have e := guarantee_le t (cost t K + 1 + d) (K+(q+1))
  rw [line] at c e
  rw [Nat.succ_mul] at hi e
  omega

theorem gain_min_attained (t : T) (K d q : Nat)
    (tail : ∀ k, K ≤ k → cost t (k+1) = cost t k + slope t)
    (lo : q * slope t ≤ d) (hi : d < (q+1) * slope t) :
    ∃ n, guarantee t (n+d) - guarantee t n = min (guarantee t d) q := by
  by_cases h : guarantee t d ≤ q
  · refine ⟨0, ?_⟩
    have := (guarantee_le t 0 0).mpr (Nat.zero_le _)
    rw [Nat.zero_add]
    omega
  · exact ⟨_, (stable_gain t K d q tail lo hi).trans (by omega)⟩

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- Number of starting masses below n satisfying p. -/
noncomputable def tally (p : Nat → Prop) : Nat → Nat := by
  classical
  exact Nat.rec 0 (fun m a => a + if p m then 1 else 0)

open Classical in
theorem tally_succ (p : Nat → Prop) (n : Nat) :
    tally p (n+1) = tally p n + (if p n then 1 else 0) := rfl

def excess (t : T) (n d k r : Nat) :=
  min n (cost t k + 1) - (cost t (k+r) + 1 - d)

theorem excess_count (t : T) (n d k r : Nat) :
    tally (fun m => guarantee t m ≤ k ∧ k+r < guarantee t (m+d)) n =
      excess t n d k r := by
  classical
  induction n with
  | zero => simp [excess]; rfl
  | succ n ih =>
    rw [tally_succ, ih]
    unfold excess
    have := guarantee_le t n k
    have := guarantee_le t (n+d) (k+r)
    split <;> omega

def totalExcess (t : T) (n d r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => totalExcess t n d r k + excess t n d k r

theorem gain_tally (t : T) (n d r K : Nat) :
    tally (fun m => guarantee t m < K ∧
      guarantee t m + r < guarantee t (m+d)) n +
      totalExcess t n d (r+1) (K-1) = totalExcess t n d r K := by
  classical
  induction K with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [totalExcess, Nat.zero_sub, Nat.add_zero] at *
      rw [tally_succ, ih]
      simp
  | succ k ih =>
    have step :
        tally (fun m => guarantee t m < k+1 ∧
          guarantee t m + r < guarantee t (m+d)) n +
        tally (fun m => guarantee t m < k ∧ k+r < guarantee t (m+d)) n =
        tally (fun m => guarantee t m < k ∧
          guarantee t m + r < guarantee t (m+d)) n + excess t n d k r := by
      rw [← excess_count]
      clear ih
      induction n with
      | zero => rfl
      | succ n h =>
        simp only [tally_succ]
        repeat' first | omega | split
    rw [Nat.add_sub_cancel, totalExcess]
    cases k with
    | zero =>
      have z : tally (fun m => guarantee t m < 0 ∧ 0+r < guarantee t (m+d)) n = 0 := by
        clear ih step
        induction n with
        | zero => rfl
        | succ n h =>
          rw [tally_succ, h]
          simp
      simp only [totalExcess, Nat.zero_sub] at *
      omega
    | succ j =>
      simp only [Nat.succ_sub_one] at ih
      rw [totalExcess, ← excess_count t n d j (r+1)]
      simp only [Nat.lt_succ_iff, Nat.succ_add, Nat.add_succ, Nat.add_zero] at step ih ⊢
      omega

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

def Hits (t : T) (d r m : Nat) : Prop :=
  guarantee t m + r < guarantee t (m+d)

theorem hits_iff (t : T) (d r m : Nat) :
    Hits t d r m ↔ cost t (guarantee t m + r) < m+d := by
  unfold Hits
  have := guarantee_le t (m+d) (guarantee t m + r)
  omega

/-- A failed budget window excludes every mass beyond its endpoint. -/
theorem no_later_hit (t : T) (d r k m : Nat)
    (fail : cost t k + d ≤ cost t (k+r)) (later : k ≤ guarantee t m) :
    ¬ Hits t d r m := by
  rw [hits_iff]
  have := interval_compare t k (guarantee t m) r later
  have := (guarantee_le t m (guarantee t m)).mp (Nat.le_refl _)
  omega

theorem endpoint_hit (t : T) (d r k : Nat)
    (win : cost t (k+r) < cost t k + d) : Hits t d r (cost t k) := by
  rw [hits_iff]
  have h := (guarantee_le t (cost t k) k).mpr (Nat.le_refl _)
  exact Nat.lt_of_le_of_lt (mono t (Nat.add_le_add_right h r)) win

/-- Exact successor query, including the case of an empty suffix. -/
theorem next_hit (t : T) (d r n k : Nat) (hk : guarantee t n = k) :
    (∃ m, n ≤ m ∧ Hits t d r m) ↔
      cost t (k+r) < cost t k + d ∧
      Hits t d r (max n (cost t (k+r) + 1 - d)) ∧
      ∀ m, n ≤ m → Hits t d r m → max n (cost t (k+r) + 1 - d) ≤ m := by
  have later (m : Nat) (h : n ≤ m) : k ≤ guarantee t m := by
    have a := guarantee_le t n (guarantee t m)
    have b := (guarantee_le t m (guarantee t m)).mp (Nat.le_refl _)
    omega
  constructor
  · rintro ⟨m, hn, hm⟩
    have win : cost t (k+r) < cost t k + d := by
      exact Nat.lt_of_not_ge (fun h => no_later_hit t d r k m h (later m hn) hm)
    refine ⟨win, ?_, ?_⟩
    · let x := max n (cost t (k+r) + 1 - d)
      have a := (guarantee_le t n k).mp (by omega)
      have b : guarantee t x ≤ k := (guarantee_le t x k).mpr (by unfold x; omega)
      have c := mono t (Nat.add_le_add_right b r)
      change Hits t d r x
      rw [hits_iff]
      have : cost t (k+r) < x+d := by unfold x; omega
      omega
    · intro j hj hit
      rw [hits_iff] at hit
      have := mono t (Nat.add_le_add_right (later j hj) r)
      omega
  · rintro ⟨_, h, _⟩
    exact ⟨_, Nat.le_max_left _ _, h⟩

theorem last_hit (t : T) (d r k : Nat)
    (win : cost t (k+r) < cost t k + d)
    (fail : cost t (k+1) + d ≤ cost t (k+1+r)) :
    Hits t d r (cost t k) ∧ ∀ m, Hits t d r m → m ≤ cost t k := by
  refine ⟨endpoint_hit t d r k win, ?_⟩
  intro m hm
  have h : ¬ k+1 ≤ guarantee t m := fun a => no_later_hit t d r _ m fail a hm
  exact (guarantee_le t m k).mp (by omega)

theorem unbounded_hits (t : T) (K d r : Nat)
    (tail : ∀ k, K ≤ k → cost t (k+1) = cost t k + slope t) :
    (∀ n, ∃ m, n ≤ m ∧ Hits t d r m) ↔ r * slope t < d := by
  constructor
  · intro h
    obtain ⟨m, hm, hit⟩ := h (cost t K + 1)
    have line : cost t (K+r) = cost t K + r * slope t := by
      clear hit h
      induction r with
      | zero => simp
      | succ r ih =>
        rw [← Nat.add_assoc K r 1, tail (K+r) (by omega), ih, Nat.succ_mul,
            Nat.add_assoc]
    have := guarantee_le t m K
    exact Nat.lt_of_not_ge (fun bad =>
      no_later_hit t d r K m (by omega) (by omega) hit)
  · intro h n
    let k := guarantee t n
    have a := window_bound t k r
    exact ⟨cost t k, (guarantee_le t n k).mp (Nat.le_refl _),
      endpoint_hit t d r k (by omega)⟩

end Pebbling.Layer.Mixed

namespace Pebbling.Layer.Mixed

/-- A single window controls all boundaries crossed in the interval. -/
theorem interval_hits (t : T) (d r n u j : Nat) (lo : n ≤ u)
    (last : guarantee t u = j+1) :
    (∀ m, n ≤ m → m ≤ u → Hits t d r m) ↔
      Hits t d r n ∧ (cost t j < n ∨ cost t (j + (r+1)) ≤ cost t j + d) := by
  have prev := guarantee_le t u j
  constructor
  · intro all
    refine ⟨all n (by omega) lo, ?_⟩
    by_cases h : cost t j < n
    · exact Or.inl h
    right
    have win := all (cost t j + 1) (by omega) (by omega)
    rw [hits_iff] at win
    have a := guarantee_le t (cost t j + 1) j
    have := mono t (x := j + (r+1)) (y := guarantee t (cost t j + 1) + r) (by omega)
    omega
  · rintro ⟨first, h⟩ m hn hu
    rw [hits_iff] at first ⊢
    have cap := (guarantee_le t u (j+1)).mp (by omega)
    have b := (guarantee_le t m (j+1)).mpr (by omega)
    by_cases same : guarantee t m ≤ guarantee t n
    · have := mono t (Nat.add_le_add_right same r)
      omega
    · have a := guarantee_le t n j
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show guarantee t m ≠ 0 by omega)
      have small := guarantee_le t m i
      have cmp := interval_compare t i j (r+1) (by omega)
      rw [show guarantee t m + r = i + (r+1) by omega]
      omega

end Pebbling.Layer.Mixed

namespace Pebbling.Layer

/-- Maximum sum of rounded-up halves for a singleton source, less one. -/
def halfCost : List Nat → Nat → Nat
  | [], k => k
  | w :: ws, k => max (w + halfCost ws k) (halfCost ws (2*k+1))

theorem half_growth (ws : List Nat) {a b : Nat} (h : a ≤ b) :
    halfCost ws a + (b-a) ≤ halfCost ws b := by
  induction ws generalizing a b with
  | nil => simp only [halfCost]; omega
  | cons w ws ih =>
    have := ih h
    have := ih (a := 2*a+1) (b := 2*b+1) (by omega)
    simp only [halfCost]
    omega

theorem half_odd (ws : List Nat) (k : Nat) :
    halfCost ws (2*k+1) = extremal ws k := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => rw [halfCost, ih, ih, extremal]

private theorem parity_stats (x : List Nat) :
    x.sum = 2 * pairs x + odds x ∧ odds x ≤ x.length := by
  induction x <;> simp only [List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, pairs, odds] <;> omega

theorem half_bound (r : Rows) (xs : List Nat) (k : Nat)
    (h : flow r (2*pairs xs) ≤ k) :
    pairs (r.flatten ++ xs) + odds (r.flatten ++ xs) ≤
      halfCost (r.map List.length) k + xs.length := by
  induction r generalizing k with
  | nil =>
    have := parity_stats xs
    simp only [flow, List.flatten_nil, List.nil_append, List.map_nil, halfCost] at *
    omega
  | cons x r ih =>
    have add (a b : List Nat) : pairs (a ++ b) = pairs a + pairs b ∧
        odds (a ++ b) = odds a + odds b := by
      induction a <;> simp only [List.nil_append,List.cons_append,pairs,odds] <;> omega
    simp only [List.flatten_cons,List.append_assoc,List.map_cons,halfCost]
    obtain ⟨p,o⟩ := add x (r.flatten ++ xs)
    rw [p,o]
    specialize ih _ (Nat.le_refl _)
    have := parity_stats x
    simp only [flow,capacity] at h
    by_cases e : flow r (2*pairs xs) ≤ odds x
    · have := half_growth (r.map List.length) (a := flow r (2*pairs xs)) (b := k) (by omega)
      omega
    · have := half_growth (r.map List.length) (a := flow r (2*pairs xs)) (b := 2*k+1) (by omega)
      omega

/-- A donor either pays twice the quota locally or loses at most the
one-quota threshold when all its pairs cross matching edges. -/
theorem double_or_sweep (r : Rows) (valid : [] ∉ r) (xs : List Nat) (t k : Nat) :
    (∃ y u, Play (xs :: (r.reverse ++ [[t]])) (y ++ [[u]]) ∧ 2*(k+1) ≤ u) ∨
    (t :: (r.flatten ++ xs)).sum ≤ ((t :: (r.flatten ++ xs)).map (· / 2)).sum +
      (extremal (r.map List.length) k + xs.length) := by
  rw [play_threshold r.reverse (by simpa using valid)]
  by_cases h : 2*(k+1)-t ≤ flow r (2*pairs xs)
  · left
    rw [flow_threshold] at h
    omega
  right
  have b := half_bound r xs _ (Nat.le_refl _)
  have g := half_growth (r.map List.length) (a := flow r (2*pairs xs)) (b := 2*k+1) (by omega)
  rw [half_odd] at g
  have := parity_stats (r.flatten ++ xs)
  have eq (a : List Nat) : (a.map (· / 2)).sum = pairs a := by
    induction a with
    | nil => rfl
    | cons x a ih => rw [List.map_cons,List.sum_cons,ih,pairs]
  rw [eq]
  simp only [List.sum_cons,pairs]
  omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- Stock lost when every pile sends all its pairs across matching edges. -/
def sweepLoss (xs : List Nat) := pairs xs + odds xs

private theorem constant_row (w v : Nat) (hv : v ≤ 1) :
    pairs (List.replicate w v) = 0 ∧ odds (List.replicate w v) = w*v := by
  have e : v = 0 ∨ v = 1 := by omega
  rcases e with rfl | rfl <;> induction w <;> simp_all [List.replicate_succ, pairs, odds, Nat.add_comm]

private theorem loss_append (a b : List Nat) :
    sweepLoss (a ++ b) = sweepLoss a + sweepLoss b := by
  unfold sweepLoss
  induction a <;> simp only [List.nil_append, List.cons_append, pairs, odds] <;> omega

/-- Every output budget is attained exactly by a single heavy source pile,
odd source padding, and internal rows of zeros or ones. -/
theorem sweep_witness (ws : List Nat) (extra k : Nat) :
    ∃ (r : Rows) (xs : List Nat), r.map List.length = ws ∧ xs.length = extra+1 ∧
      flow r (2*pairs xs) = k ∧
      sweepLoss (r.flatten ++ xs) = halfCost ws k + (extra+1) := by
  induction ws generalizing k with
  | nil =>
    refine ⟨[], (2*k+1) :: List.replicate extra 1, rfl, by simp, ?_, ?_⟩
    all_goals
      obtain ⟨p,o⟩ := constant_row extra 1 (by decide)
      simp only [flow, List.flatten_nil, List.nil_append, sweepLoss, pairs, odds,
        p, o, Nat.mul_one, halfCost]
      omega
  | cons w ws ih =>
    rcases Nat.le_total (halfCost ws (2*k+1)) (w + halfCost ws k) with h | h
    · have growth := half_growth ws (a := k) (b := 2*k+1) (by omega)
      obtain ⟨r,xs,l,m,f,s⟩ := ih k
      refine ⟨List.replicate w 1 :: r,xs,by simp [l],m,?_,?_⟩
      all_goals
        obtain ⟨p,o⟩ := constant_row w 1 (by decide)
        simp only [flow, f, capacity, List.flatten_cons, List.append_assoc,
          loss_append, s, halfCost, Nat.max_eq_left h]
        unfold sweepLoss at *
        simp only [p,o,Nat.mul_one] at *
        omega
    · obtain ⟨r,xs,l,m,f,s⟩ := ih (2*k+1)
      refine ⟨List.replicate w 0 :: r,xs,by simp [l],m,?_,?_⟩
      all_goals
        obtain ⟨p,o⟩ := constant_row w 0 (by decide)
        simp only [flow, f, capacity, List.flatten_cons, List.append_assoc,
          loss_append, s, halfCost, Nat.max_eq_right h]
        unfold sweepLoss at *
        simp only [p,o,Nat.mul_zero] at *
        omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- Characterize all uniform sweep bounds, including stock on the target. -/
theorem sweep_bound_iff (ws : List Nat) (extra k limit : Nat) :
    (∀ (r : Rows) (xs : List Nat) (t : Nat), r.map List.length = ws →
      xs.length = extra+1 → t + flow r (2*pairs xs) ≤ k →
      sweepLoss (t :: (r.flatten ++ xs)) ≤ limit) ↔
    halfCost ws k + (extra+1) ≤ limit := by
  constructor
  · intro h
    obtain ⟨r,xs,l,m,f,s⟩ := sweep_witness ws extra k
    have b := h r xs 0 l m (by omega)
    unfold sweepLoss at b s
    simp only [pairs, odds] at b
    omega
  · intro h r xs t l m f
    have b := half_bound r xs _ (Nat.le_refl _)
    rw [l,m] at b
    have g := half_growth ws (a := flow r (2*pairs xs)) (b := k) (by omega)
    simp only [sweepLoss, pairs, odds]
    omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- Canonical (pairs sent, sweep loss) points at delivery budget k.
The source has m piles. Each internal row is all ones or all zeros. -/
inductive Trade (m : Nat) : List Nat → Nat → Nat → Nat → Prop
  | source (k) : Trade m [] k k (k+m)
  | ones {ws k p l} (w) : Trade m ws k p l → Trade m (w::ws) k p (w+l)
  | zeros {ws k p l} (w) : Trade m ws (2*k+1) p l → Trade m (w::ws) k p l

private theorem pair_append (a b : List Nat) :
    pairs (a ++ b) = pairs a + pairs b := by
  induction a <;> simp_all [pairs, Nat.add_assoc]

/-- Unspent delivery budget can be credited to both coordinates. -/
theorem trade_cover (r : Rows) (xs : List Nat) (k : Nat)
    (h : flow r (2*pairs xs) ≤ k) :
    ∃ p l, Trade xs.length (r.map List.length) k p l ∧
      pairs (r.flatten ++ xs) + k ≤ p + flow r (2*pairs xs) ∧
      sweepLoss (r.flatten ++ xs) + k ≤ l + flow r (2*pairs xs) := by
  induction r generalizing k with
  | nil =>
    refine ⟨_,_,.source k,?_⟩
    have := parity_stats xs
    simp only [flow, List.flatten_nil, List.nil_append, sweepLoss] at *
    omega
  | cons x r ih =>
    have := parity_stats x
    simp only [flow, capacity] at h ⊢
    simp only [List.flatten_cons, List.append_assoc, pair_append x, loss_append x]
    by_cases e : flow r (2*pairs xs) ≤ odds x
    · obtain ⟨p,l,t,a,b⟩ := ih k (by omega)
      exact ⟨_,_,.ones x.length t, by unfold sweepLoss at *; omega⟩
    · obtain ⟨p,l,t,a,b⟩ := ih (2*k+1) (by omega)
      exact ⟨_,_,.zeros x.length t, by unfold sweepLoss at *; omega⟩

theorem Trade.realize {extra ws k p l} (t : Trade (extra+1) ws k p l) :
    ∃ (r : Rows) (xs : List Nat), r.map List.length = ws ∧ xs.length = extra+1 ∧
      flow r (2*pairs xs) ≤ k ∧ pairs (r.flatten ++ xs) = p ∧
      sweepLoss (r.flatten ++ xs) = l := by
  induction t with
  | source k =>
    refine ⟨[], (2*k+1)::List.replicate extra 1, rfl, by simp, ?_⟩
    obtain ⟨a,b⟩ := constant_row extra 1 (by decide)
    simp only [flow, List.flatten_nil, List.nil_append, sweepLoss, pairs, odds,
      a,b,Nat.mul_one]
    omega
  | ones w _ ih =>
    obtain ⟨r,xs,u,v,f,a,b⟩ := ih
    refine ⟨List.replicate w 1 :: r,xs,by simp [u],v,?_⟩
    obtain ⟨z,o⟩ := constant_row w 1 (by decide)
    simp only [flow,capacity,List.flatten_cons,List.append_assoc,pair_append,
      loss_append,a,b,z,o,Nat.mul_one]
    unfold sweepLoss
    omega
  | zeros w _ ih =>
    obtain ⟨r,xs,u,v,f,a,b⟩ := ih
    refine ⟨List.replicate w 0 :: r,xs,by simp [u],v,?_⟩
    obtain ⟨z,o⟩ := constant_row w 0 (by decide)
    simp only [flow,capacity,List.flatten_cons,List.append_assoc,pair_append,
      loss_append,a,b,z,o,Nat.mul_zero]
    unfold sweepLoss
    omega

/-- Exact simultaneous lower thresholds, including arbitrary target stock. -/
theorem trade_iff (ws : List Nat) (extra k sent loss : Nat) :
    (∃ (r : Rows) (xs : List Nat) (t : Nat), r.map List.length = ws ∧
      xs.length = extra+1 ∧ t + flow r (2*pairs xs) ≤ k ∧
      sent ≤ pairs (t :: (r.flatten ++ xs)) ∧
      loss ≤ sweepLoss (t :: (r.flatten ++ xs))) ↔
    ∃ p l, Trade (extra+1) ws k p l ∧ sent ≤ p ∧ loss ≤ l := by
  constructor
  · rintro ⟨r,xs,t,u,v,f,a,b⟩
    obtain ⟨p,l,c,d,e⟩ := trade_cover r xs k (by omega)
    rw [u,v] at c
    refine ⟨p,l,c,?_⟩
    simp only [sweepLoss,pairs,odds] at *
    omega
  · rintro ⟨p,l,c,d,e⟩
    obtain ⟨r,xs,u,v,f,a,b⟩ := c.realize
    refine ⟨r,xs,0,u,v,by omega,?_⟩
    simp only [sweepLoss,pairs,odds] at *
    omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- Row order can change flow, but preserves the canonical trade points. -/
theorem Trade.reorder {ws vs : List Nat} (h : ws.Perm vs) {m k p l}
    (t : Trade m ws k p l) : Trade m vs k p l := by
  induction h generalizing k l with
  | nil => exact t
  | cons w _ ih =>
    cases t with
    | ones _ u => exact .ones w (ih u)
    | zeros _ u => exact .zeros w (ih u)
  | swap x y =>
    cases t with
    | ones _ u =>
      cases u with
      | ones _ v =>
        rw [Nat.add_left_comm]
        exact .ones x (.ones y v)
      | zeros _ v => exact .zeros x (.ones y v)
    | zeros _ u =>
      cases u with
      | ones _ v => exact .ones x (.zeros y v)
      | zeros _ v => exact .zeros x (.zeros y v)
  | trans _ _ ih jh => exact jh (ih t)

def sentAt (k j : Nat) := 2^j * (k+1) - 1

private theorem sent_step (k j : Nat) :
    sentAt k (j+1) = sentAt (2*k+1) j := by
  unfold sentAt
  rw [Nat.pow_succ, Nat.mul_assoc, show 2*(k+1) = 2*k+1+1 by omega]

/-- Zero a prefix and put ones on every remaining row. -/
theorem prefix_trade (ws : List Nat) (m k j : Nat) (hj : j ≤ ws.length) :
    Trade m ws k (sentAt k j) ((ws.drop j).sum + (sentAt k j + m)) := by
  induction ws generalizing k j with
  | nil =>
    have : j = 0 := by simpa using hj
    subst j
    simpa [sentAt] using Trade.source (m := m) k
  | cons w ws ih =>
    cases j with
    | zero =>
      simp only [List.drop_zero, List.sum_cons, Nat.add_assoc]
      exact .ones w (ih k 0 (Nat.zero_le _))
    | succ j =>
      rw [sent_step, List.drop_succ_cons]
      exact .zeros w (ih _ j (by simpa using hj))

theorem Trade.compress {m ws k p l} (t : Trade m ws k p l)
    (s : ws.Pairwise (· ≤ ·)) :
    ∃ j ≤ ws.length, p = sentAt k j ∧ l ≤ (ws.drop j).sum + (p+m) := by
  induction t with
  | source k => exact ⟨0, by simp [sentAt]⟩
  | @ones ws k p l w _ ih =>
    obtain ⟨hw,hs⟩ := List.pairwise_cons.mp s
    obtain ⟨j,hj,e,b⟩ := ih hs
    refine ⟨j, by simp; omega, e, ?_⟩
    cases j with
    | zero => simp only [List.drop_zero, List.sum_cons] at *; omega
    | succ i =>
      have h := hw _ (List.getElem_mem (l := ws) (n := i) hj)
      rw [List.drop_succ_cons, List.drop_eq_getElem_cons hj, List.sum_cons]
      omega
  | zeros w _ ih =>
    obtain ⟨j,hj,e,b⟩ := ih (List.pairwise_cons.mp s).2
    exact ⟨j+1, by simpa using hj, by rw [sent_step]; exact e,
      by rw [List.drop_succ_cons]; exact b⟩

/-- A sorted scan of n+1 thresholds replaces the binary row choices. -/
theorem sorted_trade_iff (ws : List Nat) (extra k sent loss : Nat) :
    (∃ (r : Rows) (xs : List Nat) (t : Nat), r.map List.length = ws ∧
      xs.length = extra+1 ∧ t + flow r (2*pairs xs) ≤ k ∧
      sent ≤ pairs (t :: (r.flatten ++ xs)) ∧
      loss ≤ sweepLoss (t :: (r.flatten ++ xs))) ↔
    ∃ j ≤ ws.length, sent ≤ sentAt k j ∧
      loss ≤ ((ws.mergeSort (· ≤ ·)).drop j).sum + (sentAt k j + (extra+1)) := by
  rw [trade_iff]
  have perm := List.mergeSort_perm ws (fun a b => decide (a ≤ b))
  have sorted : (ws.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) ws
  constructor
  · rintro ⟨p,l,t,a,b⟩
    obtain ⟨j,h,rfl,c⟩ := (t.reorder perm.symm).compress sorted
    exact ⟨j, perm.length_eq ▸ h, a, Nat.le_trans b c⟩
  · rintro ⟨j,h,a,b⟩
    exact ⟨_,_,(prefix_trade _ (extra+1) k j (perm.length_eq.symm ▸ h)).reorder perm,a,b⟩

end Pebbling.Layer

namespace Pebbling.Layer

/-- Least delivery cap for one choice of zero count. -/
def requiredCap (sorted : List Nat) (m sent loss j : Nat) :=
  max sent (loss - ((sorted.drop j).sum + m)) / 2^j

theorem requiredCap_iff (sorted : List Nat) (m sent loss j k : Nat) :
    requiredCap sorted m sent loss j ≤ k ↔
    sent ≤ sentAt k j ∧ loss ≤ (sorted.drop j).sum + (sentAt k j + m) := by
  unfold requiredCap sentAt
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  have hp := Nat.mul_pos pos (Nat.succ_pos k)
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.mul_comm (k+1)]
  have eq : ∀ x y : Nat, 0 < y → (x < y ↔ x ≤ y - 1) := by
    intro x y hy
    omega
  rw [eq _ _ hp, Nat.max_le, Nat.sub_le_iff_le_add]
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem delivery_budget_iff (ws : List Nat) (extra k sent loss : Nat) :
    (∃ (r : Rows) (xs : List Nat) (t : Nat), r.map List.length = ws ∧
      xs.length = extra+1 ∧ t + flow r (2*pairs xs) ≤ k ∧
      sent ≤ pairs (t :: (r.flatten ++ xs)) ∧
      loss ≤ sweepLoss (t :: (r.flatten ++ xs))) ↔
    ∃ j ≤ ws.length, requiredCap (ws.mergeSort (· ≤ ·)) (extra+1) sent loss j ≤ k := by
  simp only [sorted_trade_iff, requiredCap_iff]

end Pebbling.Layer

namespace Pebbling.Layer

/-- A donor can send at most k pairs across its target edge while
meeting both lower bounds in the alternative sweep. -/
def DonorBudget (ws : List Nat) (extra k p l : Nat) : Prop :=
  ∃ (r : Rows) (xs : List Nat) (t : Nat), r.map List.length = ws ∧
    xs.length = extra+1 ∧ (t + flow r (2*pairs xs))/2 ≤ k ∧
    p ≤ pairs (t :: (r.flatten ++ xs)) ∧
    l ≤ sweepLoss (t :: (r.flatten ++ xs))

def paddingAt (ws : List Nat) (extra j : Nat) :=
  ((ws.mergeSort (· ≤ ·)).drop j).sum + (extra+1)

theorem donor_iff (ws : List Nat) (extra k p l : Nat) :
    DonorBudget ws extra k p l ↔
    ∃ j ≤ ws.length, p ≤ sentAt (2*k+1) j ∧
      l ≤ sentAt (2*k+1) j + paddingAt ws extra j := by
  have half : ∀ x : Nat, x/2 ≤ k ↔ x ≤ 2*k+1 := by intro x; omega
  unfold DonorBudget
  simp only [half]
  rw [sorted_trade_iff]
  simp only [paddingAt, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The increment in both sweep coordinates has the same slope. -/
theorem sent_affine (k j : Nat) :
    sentAt (2*k+1) j = sentAt 1 j + (2^j*2)*k := by
  unfold sentAt
  have h : 0 < 2^j := Nat.pow_pos (by decide)
  rw [show 2*k+1+1 = 2+2*k by omega, Nat.mul_add, ← Nat.mul_assoc]
  omega

def JointBudget (a b : List Nat) (m n k p l : Nat) : Prop :=
  ∃ x y u v, DonorBudget a m k x u ∧ DonorBudget b n 0 y v ∧
    p ≤ x+y ∧ l ≤ u+v

/-- Even with different layer profiles and source sizes, one of the
two donors can absorb the entire matching budget. -/
theorem concentrate_donors {a b : List Nat} {m n s t x y u v k : Nat}
    (ha : DonorBudget a m s x u) (hb : DonorBudget b n t y v)
    (budget : s+t ≤ k) :
    JointBudget a b m n k (x+y) (u+v) ∨ JointBudget b a n m k (x+y) (u+v) := by
  obtain ⟨i,hi,hx,hu⟩ := (donor_iff ..).mp ha
  obtain ⟨j,hj,hy,hv⟩ := (donor_iff ..).mp hb
  have point (ws : List Nat) (e r d : Nat) (h : d ≤ ws.length) :
      DonorBudget ws e r (sentAt (2*r+1) d)
        (sentAt (2*r+1) d + paddingAt ws e d) :=
    (donor_iff ..).mpr ⟨d,h,Nat.le_refl _,Nat.le_refl _⟩
  rcases Nat.le_total (2^j*2) (2^i*2) with h | h
  · have w := Nat.mul_le_mul_right t h
    have z := Nat.mul_le_mul_left (2^i*2) budget
    rw [Nat.mul_add] at z
    refine .inl ⟨_,_,_,_,point a m k i hi,point b n 0 j hj,?_⟩
    simp only [sent_affine, Nat.mul_zero, Nat.zero_add] at *
    omega
  · have w := Nat.mul_le_mul_right s h
    have z := Nat.mul_le_mul_left (2^j*2) budget
    rw [Nat.mul_add] at z
    refine .inr ⟨_,_,_,_,point b n k j hj,point a m 0 i hi,?_⟩
    simp only [sent_affine, Nat.mul_zero, Nat.zero_add] at *
    omega

end Pebbling.Layer

namespace Pebbling.Layer

theorem pooled_budget_iff (a b : List Nat) (m n k p l : Nat) :
    (∃ s t x y u v, s+t ≤ k ∧ DonorBudget a m s x u ∧
      DonorBudget b n t y v ∧ p ≤ x+y ∧ l ≤ u+v) ↔
    JointBudget a b m n k p l ∨ JointBudget b a n m k p l := by
  constructor
  · rintro ⟨s,t,x,y,u,v,h,ha,hb,hp,hl⟩
    rcases concentrate_donors ha hb h with
      ⟨i,j,r,w,f,g,c,d⟩ | ⟨i,j,r,w,f,g,c,d⟩
    · exact .inl ⟨i,j,r,w,f,g,Nat.le_trans hp c,Nat.le_trans hl d⟩
    · exact .inr ⟨i,j,r,w,f,g,Nat.le_trans hp c,Nat.le_trans hl d⟩
  · rintro (⟨x,y,u,v,f,g,c,d⟩ | ⟨x,y,u,v,f,g,c,d⟩)
    · exact ⟨k,0,x,y,u,v,by omega,f,g,c,d⟩
    · exact ⟨0,k,y,x,v,u,by omega,g,f,by omega,by omega⟩

end Pebbling.Layer

namespace Pebbling.Layer

abbrev Profiles := List (List Nat × Nat)

/-- With single = true each split must leave one side unfunded.
The second profile entry counts source vertices beyond the first. -/
def Pool (single : Bool) : Profiles → Nat → Nat → Nat → Prop
  | [], _, p, l => p = 0 ∧ l = 0
  | (ws,e) :: ds, k, p, l =>
    ∃ s t x y u v, s+t ≤ k ∧ (single = true → s = 0 ∨ t = 0) ∧
      DonorBudget ws e s x u ∧ Pool single ds t y v ∧
      p ≤ x+y ∧ l ≤ u+v

private theorem donor_ray {ws : List Nat} {e s x u : Nat}
    (h : DonorBudget ws e s x u) :
    ∃ a b d : Nat, x ≤ a+d*s ∧ u ≤ b+d*s ∧
      ∀ r, DonorBudget ws e r (a+d*r) (b+d*r) := by
  obtain ⟨j,hj,hx,hu⟩ := (donor_iff ..).mp h
  rw [sent_affine] at hx hu
  refine ⟨sentAt 1 j, sentAt 1 j + paddingAt ws e j, 2^j*2, hx, by omega, ?_⟩
  intro r
  apply (donor_iff ..).mpr
  refine ⟨j,hj,?_⟩
  rw [sent_affine]
  omega

/-- A single affine family dominates the requested point at k and
is attainable with at most one funded donor at every budget. -/
theorem pool_ray {ds : Profiles} {k p l : Nat} (h : Pool false ds k p l) :
    ∃ a b d : Nat, p ≤ a+d*k ∧ l ≤ b+d*k ∧
      ∀ r, Pool true ds r (a+d*r) (b+d*r) := by
  induction ds generalizing k p l with
  | nil =>
    simp only [Pool] at h
    exact ⟨0,0,0,by omega,by omega,by simp [Pool]⟩
  | cons head ds ih =>
    obtain ⟨ws,e⟩ := head
    rw [Pool] at h
    obtain ⟨s,t,x,y,u,v,hk,_,hx,hy,hp,hl⟩ := h
    obtain ⟨a,b,d,hx,hu,A⟩ := donor_ray hx
    obtain ⟨c,f,g,hy,hv,B⟩ := ih hy
    rcases Nat.le_total g d with hgd | hdg
    · have h₁ := Nat.mul_le_mul_right t hgd
      have h₂ := Nat.mul_le_mul_left d hk
      rw [Nat.mul_add] at h₂
      refine ⟨a+c,b+f,d,by omega,by omega,?_⟩
      intro r
      rw [Pool]
      exact ⟨r,0,_,_,_,_,by omega,fun _ => .inr rfl,A r,B 0,by omega,by omega⟩
    · have h₁ := Nat.mul_le_mul_right s hdg
      have h₂ := Nat.mul_le_mul_left g hk
      rw [Nat.mul_add] at h₂
      refine ⟨a+c,b+f,g,by omega,by omega,?_⟩
      intro r
      rw [Pool]
      exact ⟨0,r,_,_,_,_,by omega,fun _ => .inl rfl,A 0,B r,by omega,by omega⟩

theorem finite_pool_iff (ds : Profiles) (k p l : Nat) :
    Pool false ds k p l ↔ Pool true ds k p l := by
  constructor
  · intro h
    obtain ⟨a,b,d,hp,hl,H⟩ := pool_ray h
    have point := H k
    cases ds with
    | nil => exact h
    | cons head ds =>
      obtain ⟨ws,e⟩ := head
      rw [Pool] at point ⊢
      obtain ⟨s,t,x,y,u,v,hk,hz,hx,hy,hq,hw⟩ := point
      exact ⟨s,t,x,y,u,v,hk,hz,hx,hy,Nat.le_trans hp hq,Nat.le_trans hl hw⟩
  · induction ds generalizing k p l with
    | nil => exact id
    | cons head ds ih =>
      obtain ⟨ws,e⟩ := head
      simp only [Pool]
      rintro ⟨s,t,x,y,u,v,hk,_,hx,hy,hp,hl⟩
      exact ⟨s,t,x,y,u,v,hk,by simp,hx,ih _ _ _ hy,hp,hl⟩

end Pebbling.Layer

namespace Pebbling.Layer

/-- Sent and loss intercepts, followed by their common increment. -/
structure BudgetRay where
  sent : Nat
  loss : Nat
  step : Nat

def BudgetRay.join (a b : BudgetRay) : BudgetRay :=
  ⟨a.sent+b.sent, a.loss+b.loss, max a.step b.step⟩

def localRay (ws : List Nat) (e j : Nat) : BudgetRay :=
  ⟨sentAt 1 j, sentAt 1 j + paddingAt ws e j, 2^j*2⟩

def rays : Profiles → List BudgetRay
  | [] => [⟨0,0,0⟩]
  | (ws,e) :: ds =>
    (List.range (ws.length+1)).flatMap fun j =>
      (rays ds).map (localRay ws e j).join

theorem rays_iff (ds : Profiles) (k p l : Nat) :
    Pool false ds k p l ↔ ∃ a ∈ rays ds,
      p ≤ a.sent+a.step*k ∧ l ≤ a.loss+a.step*k := by
  induction ds generalizing k p l with
  | nil => simp [Pool, rays]
  | cons head ds ih =>
    obtain ⟨ws,e⟩ := head
    simp only [Pool, rays, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨s,t,x,y,u,v,hk,_,hx,hy,hp,hl⟩
      obtain ⟨j,hj,hx,hu⟩ := (donor_iff ..).mp hx
      rw [sent_affine] at hx hu
      obtain ⟨b,hb,hy,hv⟩ := (ih ..).mp hy
      refine ⟨_,⟨j,by omega,b,hb,rfl⟩,?_⟩
      let d := max (2^j*2) b.step
      have h₁ := Nat.mul_le_mul_right s (Nat.le_max_left (2^j*2) b.step)
      have h₂ := Nat.mul_le_mul_right t (Nat.le_max_right (2^j*2) b.step)
      have h₃ := Nat.mul_le_mul_left d hk
      rw [Nat.mul_add] at h₃
      simp only [BudgetRay.join, localRay]
      unfold d at h₃
      omega
    · rintro ⟨_,⟨j,hj,b,hb,rfl⟩,hp,hl⟩
      simp only [BudgetRay.join, localRay] at hp hl
      have A (r : Nat) : DonorBudget ws e r (sentAt (2*r+1) j)
          (sentAt (2*r+1) j + paddingAt ws e j) :=
        (donor_iff ..).mpr ⟨j,by omega,Nat.le_refl _,Nat.le_refl _⟩
      have B (r : Nat) := (ih r (b.sent+b.step*r) (b.loss+b.step*r)).mpr
        ⟨b,hb,Nat.le_refl _,Nat.le_refl _⟩
      rcases Nat.le_total b.step (2^j*2) with h | h
      · rw [Nat.max_eq_left h] at hp hl
        refine ⟨k,0,_,_,_,_,by omega,by simp,A k,B 0,?_⟩
        rw [sent_affine]
        omega
      · rw [Nat.max_eq_right h] at hp hl
        refine ⟨0,k,_,_,_,_,by omega,by simp,A 0,B k,?_⟩
        simp only [Nat.mul_zero, Nat.zero_add]
        omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- A finite dominance check at K certifies every later budget, including
queries whose coordinates lie below the translation amount. -/
theorem pool_translation (ds : Profiles) (K D : Nat)
    (bound : ∀ a ∈ rays ds, a.step ≤ D)
    (cover : ∀ a ∈ rays ds, ∃ b ∈ rays ds, b.step = D ∧
      a.sent+a.step*K ≤ b.sent+D*K ∧ a.loss+a.step*K ≤ b.loss+D*K)
    (r p l : Nat) :
    Pool false ds (K+r) p l ↔ Pool false ds K (p-D*r) (l-D*r) := by
  rw [rays_iff, rays_iff]
  constructor
  · rintro ⟨a,ha,hp,hl⟩
    have h := Nat.mul_le_mul_right r (bound a ha)
    rw [Nat.mul_add] at hp hl
    exact ⟨a,ha,by omega,by omega⟩
  · rintro ⟨a,ha,hp,hl⟩
    obtain ⟨b,hb,he,hx,hy⟩ := cover a ha
    refine ⟨b,hb,?_⟩
    rw [he, Nat.mul_add]
    omega

end Pebbling.Layer

namespace Pebbling.Layer

private def sentBound (k : Nat) : List BudgetRay → Nat
  | [] => 0
  | a :: as => max (a.sent + a.step*k) (sentBound k as)

private theorem sent_le_bound (k : Nat) (as : List BudgetRay)
    (a : BudgetRay) (ha : a ∈ as) : a.sent + a.step*k ≤ sentBound k as := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
    rw [sentBound]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- Even one successful positive jump forces fastest-ray coverage.
A slower witness at the later budget gives a strictly better starting
point, so the search terminates by the finite sent bound. -/
theorem cover_of_jump (ds : Profiles) (k D r : Nat)
    (bound : ∀ a ∈ rays ds, a.step ≤ D)
    (jump : ∀ p l, Pool false ds k p l →
      Pool false ds (k+(r+1)) (p+D*(r+1)) (l+D*(r+1)))
    (a : BudgetRay) (ha : a ∈ rays ds) :
    ∃ b ∈ rays ds, b.step = D ∧
      a.sent+a.step*k ≤ b.sent+D*k ∧ a.loss+a.step*k ≤ b.loss+D*k := by
  have start := (rays_iff ds k (a.sent+a.step*k) (a.loss+a.step*k)).mpr
    ⟨a,ha,Nat.le_refl _,Nat.le_refl _⟩
  obtain ⟨b,hb,hp,hl⟩ := (rays_iff ..).mp (jump _ _ start)
  rw [Nat.mul_add b.step k] at hp hl
  by_cases eq : b.step = D
  · rw [eq] at hp hl
    exact ⟨b,hb,eq,by omega,by omega⟩
  have lt : b.step < D := Nat.lt_of_le_of_ne (bound b hb) eq
  have gain : b.step*(r+1) < D*(r+1) := Nat.mul_lt_mul_of_pos_right lt (show 0 < r+1 by omega)
  have progress : a.sent+a.step*k < b.sent+b.step*k := by omega
  obtain ⟨c,hc,he,hu,hv⟩ := cover_of_jump ds k D r bound jump b hb
  exact ⟨c,hc,he,by omega,by omega⟩
termination_by sentBound k (rays ds) - (a.sent+a.step*k)
decreasing_by
  have := sent_le_bound k (rays ds) b hb
  omega

/-- Testing a single jump of any positive length detects the whole tail. -/
theorem jump_iff_tail (ds : Profiles) (k D r : Nat)
    (bound : ∀ a ∈ rays ds, a.step ≤ D) :
    (∀ p l, Pool false ds k p l →
      Pool false ds (k+(r+1)) (p+D*(r+1)) (l+D*(r+1))) ↔
    ∀ t p l, Pool false ds (k+t) p l ↔ Pool false ds k (p-D*t) (l-D*t) := by
  constructor
  · intro h
    exact pool_translation ds k D bound (cover_of_jump ds k D r bound h)
  · intro h p l hp
    rw [h]
    simpa using hp

end Pebbling.Layer

namespace Pebbling.Layer

/-- Keep a maximizing ray as a witness, including in the zero-slope case. -/
def fastest (seed : BudgetRay) : List BudgetRay → BudgetRay
  | [] => seed
  | a :: as =>
    let b := fastest seed as
    if b.step ≤ a.step then a else b

theorem fastest_spec (s : BudgetRay) (xs : List BudgetRay) :
    fastest s xs ∈ s :: xs ∧ ∀ a ∈ s :: xs, a.step ≤ (fastest s xs).step := by
  induction xs with
  | nil => simp [fastest]
  | cons x xs ih =>
    obtain ⟨hm, hb⟩ := ih
    simp only [List.mem_cons] at hm hb ⊢
    rw [fastest]
    dsimp
    split
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rintro a (h|h|h)
      · exact Nat.le_trans (hb a (.inl h)) (by assumption)
      · subst a; omega
      · exact Nat.le_trans (hb a (.inr h)) (by assumption)
    · refine ⟨by grind, ?_⟩
      rintro a (h|h|h)
      · exact hb a (.inl h)
      · subst a; omega
      · exact hb a (.inr h)

/-- First budget where a strictly faster ray b dominates a. -/
def catchUp (a b : BudgetRay) : Nat :=
  let gap := b.step - a.step
  (max (a.sent - b.sent) (a.loss - b.loss) + (gap - 1)) / gap

theorem catchUp_le (a b : BudgetRay) (k : Nat) (h : a.step < b.step) :
    catchUp a b ≤ k ↔
    a.sent+a.step*k ≤ b.sent+b.step*k ∧ a.loss+a.step*k ≤ b.loss+b.step*k := by
  unfold catchUp
  dsimp
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul,
    Nat.mul_comm k, Nat.sub_mul]
  have := Nat.mul_le_mul_right k (Nat.le_of_lt h)
  omega

private def firstCover (a f : BudgetRay) : List BudgetRay → Nat
  | [] => catchUp a f
  | b :: bs =>
    if b.step = f.step then min (catchUp a b) (firstCover a f bs)
    else firstCover a f bs

private theorem firstCover_le (a f : BudgetRay) (xs : List BudgetRay) (k : Nat) :
    firstCover a f xs ≤ k ↔
    ∃ b ∈ f :: xs, b.step = f.step ∧ catchUp a b ≤ k := by
  induction xs with
  | nil => simp [firstCover]
  | cons b bs ih =>
    rw [firstCover]
    split
    · rw [show ∀ x y : Nat, min x y ≤ k ↔ x ≤ k ∨ y ≤ k from by intros; omega, ih]
      simp only [List.mem_cons]
      grind
    · rw [ih]
      simp only [List.mem_cons]
      grind

private def cutoffAux (f : BudgetRay) (xs : List BudgetRay) : List BudgetRay → Nat
  | [] => 0
  | a :: as => max (firstCover a f xs) (cutoffAux f xs as)

private theorem cutoffAux_le (f : BudgetRay) (xs ys : List BudgetRay) (k : Nat) :
    cutoffAux f xs ys ≤ k ↔ ∀ a ∈ ys, firstCover a f xs ≤ k := by
  induction ys with
  | nil => simp [cutoffAux]
  | cons a as ih => simp [cutoffAux, Nat.max_le, ih]

def peak (ds : Profiles) := fastest ⟨0,0,0⟩ (rays ds)

private theorem peak_spec (ds : Profiles) :
    peak ds ∈ rays ds ∧ ∀ a ∈ rays ds, a.step ≤ (peak ds).step := by
  have hz : (⟨0,0,0⟩ : BudgetRay) ∈ rays ds ∨ ∃ b ∈ rays ds, 0 < b.step := by
    induction ds with
    | nil => simp [rays]
    | cons x ds ih =>
      obtain ⟨ws,e⟩ := x
      have ht : ∃ b, b ∈ rays ds := by grind
      obtain ⟨b,hb⟩ := ht
      right
      refine ⟨(localRay ws e 0).join b, ?_, ?_⟩
      · rw [rays]
        exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨b,hb,rfl⟩⟩
      · simp [BudgetRay.join, localRay]; omega
  unfold peak
  obtain ⟨hm,hb⟩ := fastest_spec ⟨0,0,0⟩ (rays ds)
  simp only [List.mem_cons] at hm hb
  refine ⟨?_, fun a ha => hb a (.inr ha)⟩
  rcases hm with he|he
  · rw [he] at hb ⊢
    rcases hz with h|⟨b,hb',pos⟩
    · exact h
    · exact False.elim (Nat.not_le_of_gt pos (hb b (.inr hb')))
  · exact he

def cutoff (ds : Profiles) := cutoffAux (peak ds) (rays ds) (rays ds)

/-- Executable least budget for every positive jump length. -/
theorem cutoff_iff_jump (ds : Profiles) (k r : Nat) :
    cutoff ds ≤ k ↔
    ∀ p l, Pool false ds k p l →
      Pool false ds (k+(r+1)) (p+(peak ds).step*(r+1)) (l+(peak ds).step*(r+1)) := by
  obtain ⟨hm,hb⟩ := peak_spec ds
  rw [cutoff, cutoffAux_le]
  constructor
  · intro h
    apply (jump_iff_tail ds k _ r hb).mpr
    apply pool_translation ds k _ hb
    intro a ha
    obtain ⟨b,hb',he,ht⟩ := (firstCover_le ..).mp (h a ha)
    have mem : b ∈ rays ds := by grind
    by_cases eq : a.step = (peak ds).step
    · exact ⟨a,ha,eq,by rw [eq]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    have lt := hb a ha
    have hc := (catchUp_le a b k (by omega)).mp ht
    rw [he] at hc
    exact ⟨b,mem,he,hc⟩
  · intro jump a ha
    apply (firstCover_le ..).mpr
    by_cases eq : a.step = (peak ds).step
    · exact ⟨a,List.mem_cons_of_mem _ ha,eq,by simp [catchUp]⟩
    obtain ⟨b,mem,he,hc⟩ := cover_of_jump ds k _ r hb jump a ha
    have lt := hb a ha
    refine ⟨b,List.mem_cons_of_mem _ mem,he,(catchUp_le a b k (by omega)).mpr ?_⟩
    rwa [he]

end Pebbling.Layer

namespace Pebbling.Layer

def BudgetRay.covers (b a : BudgetRay) (k : Nat) : Prop :=
  a.sent+a.step*k ≤ b.sent+b.step*k ∧ a.loss+a.step*k ≤ b.loss+b.step*k

/-- Pareto maximal, with coincident endpoints assigned to the fastest ray. -/
def owns (ds : Profiles) (a : BudgetRay) (k : Nat) : Prop :=
  a ∈ rays ds ∧ ∀ b ∈ rays ds, b.covers a k → a.covers b k ∧ b.step ≤ a.step

/-- Escape a slower ray by passing either coordinate or matching both. -/
def releaseAt (b a : BudgetRay) :=
  min (catchUp b a) (min
    (catchUp ⟨b.sent+1,0,b.step⟩ a)
    (catchUp ⟨0,b.loss+1,b.step⟩ a))

theorem releaseAt_le (b a : BudgetRay) (k : Nat) (h : b.step < a.step) :
    releaseAt b a ≤ k ↔ ¬ (b.covers a k ∧ ¬ a.covers b k) := by
  have m (x y : Nat) : min x y ≤ k ↔ x ≤ k ∨ y ≤ k := by omega
  unfold releaseAt
  rw [m, m, catchUp_le b a k h, catchUp_le ⟨b.sent+1,0,b.step⟩ a k h,
    catchUp_le ⟨0,b.loss+1,b.step⟩ a k h]
  have := Nat.mul_le_mul_right k (Nat.le_of_lt h)
  simp only [BudgetRay.covers]
  omega

/-- Slower competitors impose inclusive starts, faster ones exclusive ends. -/
theorem owns_iff (ds : Profiles) (a : BudgetRay) (k : Nat) :
    owns ds a k ↔ a ∈ rays ds ∧
      (∀ b ∈ rays ds, b.step = a.step → b.covers a 0 → a.covers b 0) ∧
      (∀ b ∈ rays ds, b.step < a.step → releaseAt b a ≤ k) ∧
      (∀ b ∈ rays ds, a.step < b.step → k < catchUp a b) := by
  constructor
  · rintro ⟨ha,H⟩
    refine ⟨ha, ?_, ?_, ?_⟩
    · intro b hb e c
      specialize H b hb
      simp [BudgetRay.covers,e] at H c ⊢
      grind
    · intro b hb lt
      apply (releaseAt_le b a k lt).mpr
      intro bad
      exact bad.2 (H b hb bad.1).1
    · intro b hb lt
      apply Nat.lt_of_not_ge
      intro h
      exact Nat.not_le_of_gt lt (H b hb ((catchUp_le a b k lt).mp h)).2
  · rintro ⟨ha,E,S,F⟩
    refine ⟨ha, ?_⟩
    intro b hb c
    have le : b.step ≤ a.step := by
      apply Nat.le_of_not_gt
      intro lt
      exact Nat.not_le_of_gt (F b hb lt) ((catchUp_le a b k lt).mpr c)
    refine ⟨?_,le⟩
    by_cases e : b.step = a.step
    · specialize E b hb e
      simp [BudgetRay.covers,e] at E c ⊢
      grind
    · have lt : b.step < a.step := by omega
      exact Classical.byContradiction fun n => (releaseAt_le b a k lt).mp (S b hb lt) ⟨c,n⟩

theorem owns_interval {ds : Profiles} {a : BudgetRay} {i j k : Nat}
    (hi : owns ds a i) (hk : owns ds a k) (ij : i ≤ j) (jk : j ≤ k) :
    owns ds a j := by
  rw [owns_iff] at hi hk ⊢
  exact ⟨hi.1, hi.2.1, fun b hb lt => Nat.le_trans (hi.2.2.1 b hb lt) ij,
    fun b hb lt => Nat.lt_of_le_of_lt jk (hk.2.2.2 b hb lt)⟩

end Pebbling.Layer

namespace Pebbling.Layer

/-- Maximize among the rays meeting both lower bounds, breaking ties by speed. -/
private theorem maximal_ray (xs : List BudgetRay) (k p l : Nat)
    (h : ∃ a ∈ xs, p ≤ a.sent+a.step*k ∧ l ≤ a.loss+a.step*k) :
    ∃ a ∈ xs, p ≤ a.sent+a.step*k ∧ l ≤ a.loss+a.step*k ∧
      ∀ b ∈ xs, b.covers a k → a.covers b k ∧ b.step ≤ a.step := by
  classical
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases tail : ∃ a ∈ xs, p ≤ a.sent+a.step*k ∧ l ≤ a.loss+a.step*k
    · obtain ⟨a,ha,hp,hl,H⟩ := ih tail
      by_cases good : x.covers a k → a.covers x k ∧ x.step ≤ a.step
      · refine ⟨a,by simp [ha],hp,hl,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact good
        · exact H b hb
      · unfold BudgetRay.covers at *
        refine ⟨x,by simp,by omega,by omega,?_⟩
        intro b hb c
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · specialize H b hb
          omega
    · simp only [List.mem_cons] at h
      obtain ⟨a,ha,hp,hl⟩ := h
      rcases ha with rfl | ha
      · refine ⟨a,by simp,hp,hl,?_⟩
        intro b hb c
        unfold BudgetRay.covers at *
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact False.elim (tail ⟨b,hb,by omega,by omega⟩)
      · exact False.elim (tail ⟨a,ha,hp,hl⟩)

theorem pool_iff_owner (ds : Profiles) (k p l : Nat) :
    Pool false ds k p l ↔ ∃ a, owns ds a k ∧
      p ≤ a.sent+a.step*k ∧ l ≤ a.loss+a.step*k := by
  rw [rays_iff]
  constructor
  · intro h
    obtain ⟨a,ha,hp,hl,H⟩ := maximal_ray _ _ _ _ h
    exact ⟨a,⟨ha,H⟩,hp,hl⟩
  · rintro ⟨a,ha,hp,hl⟩
    exact ⟨a,ha.1,hp,hl⟩

/-- For a frontier owner, even one successful positive jump at peak speed
forces the owner itself to have peak speed. -/
theorem owner_jump {ds : Profiles} {a : BudgetRay} {k : Nat}
    (h : owns ds a k) (r : Nat) :
    Pool false ds (k+(r+1)) (a.sent+a.step*k+(peak ds).step*(r+1))
      (a.loss+a.step*k+(peak ds).step*(r+1)) ↔ a.step = (peak ds).step := by
  rw [rays_iff]
  constructor
  · rintro ⟨b,hb,hp,hl⟩
    rw [Nat.mul_add b.step k] at hp hl
    have bound := (peak_spec ds).2 b hb
    have le := Nat.mul_le_mul_right (r+1) bound
    obtain ⟨c,s⟩ := h.2 b hb ⟨by omega,by omega⟩
    have := (peak_spec ds).2 a h.1
    unfold BudgetRay.covers at c
    by_cases lt : b.step < (peak ds).step
    · have := Nat.mul_lt_mul_of_pos_right lt (show 0 < r+1 by omega)
      omega
    · omega
  · intro e
    refine ⟨a,h.1,?_⟩
    simp [Nat.mul_add, Nat.add_assoc, e]

theorem cutoff_iff_owners (ds : Profiles) (k : Nat) :
    cutoff ds ≤ k ↔ ∀ a, owns ds a k → a.step = (peak ds).step := by
  rw [cutoff_iff_jump ds k 0]
  constructor
  · intro jump a h
    exact (owner_jump h 0).mp (jump _ _ ((rays_iff ..).mpr
      ⟨a,h.1,Nat.le_refl _,Nat.le_refl _⟩))
  · intro fast p l h
    obtain ⟨a,ha,hp,hl⟩ := (pool_iff_owner ..).mp h
    apply (rays_iff ..).mpr
    refine ⟨a,ha.1,?_⟩
    rw [Nat.mul_add a.step k, ← fast a ha]
    omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- A fixed demand translated at the largest available rate. -/
def Survives (ds : Profiles) (k p l r : Nat) : Prop :=
  Pool false ds (k+r) (p+(peak ds).step*r) (l+(peak ds).step*r)

/-- A ray pays the rate shortfall out of its smaller initial slack.
The two initial inequalities prevent truncated subtraction from admitting
an infeasible demand at time zero. -/
theorem survives_iff (ds : Profiles) (k p l r : Nat) :
    Survives ds k p l r ↔ ∃ a ∈ rays ds,
      p ≤ a.sent+a.step*k ∧ l ≤ a.loss+a.step*k ∧
      (a.step = (peak ds).step ∨
       r ≤ min (a.sent+a.step*k-p) (a.loss+a.step*k-l) /
         ((peak ds).step-a.step)) := by
  unfold Survives
  rw [rays_iff]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  have bound := (peak_spec ds).2 a ha
  rw [Nat.mul_add a.step k]
  by_cases e : a.step = (peak ds).step
  · rw [e]
    omega
  · have pos : 0 < (peak ds).step-a.step := by omega
    rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm r, Nat.sub_mul]
    have := Nat.mul_le_mul_right r bound
    omega

theorem survives_prefix {ds : Profiles} {k p l r s : Nat}
    (h : Survives ds k p l r) (le : s ≤ r) : Survives ds k p l s := by
  obtain ⟨a,ha,hp,hl,horizon⟩ := (survives_iff ..).mp h
  exact (survives_iff ..).mpr ⟨a,ha,hp,hl,horizon.imp_right (Nat.le_trans le)⟩

/-- One test at the remaining cutoff distance certifies all jump lengths. -/
theorem survives_forever (ds : Profiles) (k p l : Nat) :
    (∀ r, Survives ds k p l r) ↔ Survives ds k p l (cutoff ds-k) := by
  constructor
  · exact fun h => h _
  · intro h r
    unfold Survives at h
    obtain ⟨a,ha,hp,hl⟩ := (pool_iff_owner ..).mp h
    have e := (cutoff_iff_owners ds (k+(cutoff ds-k))).mp (by omega) a ha
    rw [e, Nat.mul_add] at hp hl
    apply (survives_iff ..).mpr
    refine ⟨a,ha.1,?_,?_,Or.inl e⟩ <;> rw [e] <;> omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- Feasibility along a demand path with independent sent and loss rates. -/
def Tracks (ds : Profiles) (k p l u v r : Nat) : Prop :=
  Pool false ds (k+r) (p+u*r) (l+v*r)

/-- A faster supply has an entry time, a faster demand an exit time.
At equal rates the initial comparison decides the whole half-line. -/
def rateWindow (x d p u r : Nat) : Prop :=
  if u < d then p-x ≤ (d-u)*r
  else p ≤ x ∧ (u-d)*r ≤ x-p

theorem rateWindow_iff (x d p u r : Nat) :
    rateWindow x d p u r ↔ p+u*r ≤ x+d*r := by
  unfold rateWindow
  split
  · have := Nat.mul_le_mul_right r (show u ≤ d by omega)
    rw [Nat.sub_mul]
    omega
  · have := Nat.mul_le_mul_right r (show d ≤ u by omega)
    rw [Nat.sub_mul]
    omega

theorem tracks_iff (ds : Profiles) (k p l u v r : Nat) :
    Tracks ds k p l u v r ↔ ∃ a ∈ rays ds,
      rateWindow (a.sent+a.step*k) a.step p u r ∧
      rateWindow (a.loss+a.step*k) a.step l v r := by
  unfold Tracks
  rw [rays_iff]
  simp only [rateWindow_iff, Nat.mul_add, Nat.add_assoc]

/-- Once all owners are fastest, each strictly slower demand coordinate
is automatic after at most its initial demand many jumps. -/
theorem tracks_tail (ds : Profiles) (k p l u v r : Nat)
    (hu : u ≤ (peak ds).step) (hv : v ≤ (peak ds).step)
    (hc : cutoff ds ≤ k+r) (hp : p ≤ r) (hl : l ≤ r) :
    Tracks ds k p l u v r ↔ ∃ a ∈ rays ds, a.step = (peak ds).step ∧
      (u = a.step → p ≤ a.sent+a.step*k) ∧
      (v = a.step → l ≤ a.loss+a.step*k) := by
  constructor
  · intro h
    obtain ⟨a,ha,h₁,h₂⟩ := (pool_iff_owner ..).mp h
    rw [Nat.mul_add] at h₁ h₂
    refine ⟨a,ha.1,(cutoff_iff_owners ds _).mp hc a ha,?_,?_⟩
    · intro e
      rw [e] at h₁
      omega
    · intro e
      rw [e] at h₂
      omega
  · rintro ⟨a,ha,e,h₁,h₂⟩
    rw [← e] at hu hv
    apply (tracks_iff ..).mpr
    refine ⟨a,ha,?_,?_⟩
    · unfold rateWindow
      split
      · have := Nat.mul_le_mul_right r (show 1 ≤ a.step-u by omega)
        rw [Nat.one_mul] at this
        omega
      · have eq : u = a.step := by omega
        simp [eq,h₁ eq]
    · unfold rateWindow
      split
      · have := Nat.mul_le_mul_right r (show 1 ≤ a.step-v by omega)
        rw [Nat.one_mul] at this
        omega
      · have eq : v = a.step := by omega
        simp [eq,h₂ eq]

end Pebbling.Layer

namespace Pebbling.Layer

/-- Any prescribed finite gap can occur even with one donor. -/
theorem tracks_gap (n r : Nat) :
    Tracks [([n+3],0)] 0 1 (n+5) 1 3 r ↔ r = 0 ∨ n+1 ≤ r := by
  unfold Tracks
  rw [rays_iff]
  change (∃ a ∈ ([(localRay [n+3] 0 0).join ⟨0,0,0⟩,
    (localRay [n+3] 0 1).join ⟨0,0,0⟩] : List BudgetRay),
    1+1*r ≤ a.sent+a.step*(0+r) ∧ n+5+3*r ≤ a.loss+a.step*(0+r)) ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right,
    exists_or, exists_eq_left]
  simp [BudgetRay.join, localRay, sentAt, paddingAt]
  <;> omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- The allocation may depend on the realized split of the reserve. -/
def CoversReserve (ds : Profiles) (k p l n : Nat) : Prop :=
  ∀ i ≤ n, Pool false ds k (p+i) (l+(n-i))

def SentCut (ds : Profiles) (k p i : Nat) : Prop :=
  i = 0 ∨ ∃ a ∈ rays ds, a.sent+a.step*k+1 = p+i

/-- Test only the first split and the first split after each sent capacity. -/
theorem reserve_iff_cuts (ds : Profiles) (k p l n : Nat) :
    CoversReserve ds k p l n ↔
      ∀ i ≤ n, SentCut ds k p i → Pool false ds k (p+i) (l+(n-i)) := by
  constructor
  · exact fun h i hi _ => h i hi
  intro h i hi
  induction i with
  | zero => exact h 0 hi (Or.inl rfl)
  | succ i ih =>
    by_cases hc : SentCut ds k p (i+1)
    · exact h _ hi hc
    obtain ⟨a,ha,hp,hl⟩ := (rays_iff ..).mp (ih (by omega))
    have hn : a.sent+a.step*k+1 ≠ p+(i+1) :=
      fun e => hc (Or.inr ⟨a,ha,e⟩)
    exact (rays_iff ..).mpr ⟨a,ha,by omega,by omega⟩

/-- A cut with no feasible ray gives a sharp upper bound for all reserves. -/
theorem reserve_lt_failure {ds : Profiles} {k p l n i j : Nat}
    (h : CoversReserve ds k p l n)
    (bad : ¬ Pool false ds k (p+i) (l+j)) : n < i+j := by
  apply Nat.lt_of_not_ge
  intro hn
  obtain ⟨a,ha,hp,hl⟩ := (rays_iff ..).mp (h i (by omega))
  exact bad ((rays_iff ..).mpr ⟨a,ha,hp,by omega⟩)

end Pebbling.Layer

namespace Pebbling.Layer

/-- A fixed allocation can always protect half the adaptive reserve. -/
theorem reserve_midpoint {ds : Profiles} {k p l n : Nat}
    (h : CoversReserve ds k p l n) :
    Pool false ds k (p+n/2) (l+n/2) := by
  obtain ⟨a,ha,hp,hl⟩ := (rays_iff ..).mp (h (n/2) (by omega))
  exact (rays_iff ..).mpr ⟨a,ha,hp,by omega⟩

/-- Two overlapping rectangles attain the odd upper bound whenever
the next diagonal point is absent. -/
theorem reserve_sharp {ds : Profiles} {k p l m : Nat}
    (left : Pool false ds k (p+m) (l+(2*m+1)))
    (right : Pool false ds k (p+(2*m+1)) (l+m))
    (gap : ¬ Pool false ds k (p+(m+1)) (l+(m+1))) (n : Nat) :
    CoversReserve ds k p l n ↔ n ≤ 2*m+1 := by
  constructor
  · intro h
    have := reserve_lt_failure h gap
    omega
  intro hn i hi
  by_cases e : i ≤ m
  · obtain ⟨a,ha,hp,hl⟩ := (rays_iff ..).mp left
    exact (rays_iff ..).mpr ⟨a,ha,by omega,by omega⟩
  · obtain ⟨a,ha,hp,hl⟩ := (rays_iff ..).mp right
    exact (rays_iff ..).mpr ⟨a,ha,by omega,by omega⟩

end Pebbling.Layer

namespace Pebbling.Layer

/-- One budget ray serves a whole interval of realized splits. -/
def Serves (k p l n i : Nat) (a : BudgetRay) : Prop :=
  p+i ≤ a.sent+a.step*k ∧ l+(n-i) ≤ a.loss+a.step*k

def Menu (ds : Profiles) (k p l n s : Nat) (xs : List BudgetRay) : Prop :=
  xs ⊆ rays ds ∧ ∀ i, s ≤ i → i ≤ n → ∃ a ∈ xs, Serves k p l n i a

def Incompatible (ds : Profiles) (k p l n i j : Nat) : Prop :=
  ∀ a ∈ rays ds, Serves k p l n i a → ¬ Serves k p l n j a

private theorem bestRay (P : BudgetRay → Prop) (f : BudgetRay → Nat)
    (xs : List BudgetRay) (h : ∃ a ∈ xs, P a) :
    ∃ a ∈ xs, P a ∧ ∀ b ∈ xs, P b → f b ≤ f a := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases t : ∃ a ∈ xs, P a
    · obtain ⟨a,ha,pa,top⟩ := ih t
      by_cases e : P x ∧ f a ≤ f x
      · refine ⟨x,by simp,e.1,?_⟩
        intro b hb pb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact Nat.le_refl _
        exact Nat.le_trans (top b hb pb) e.2
      refine ⟨a,by simp [ha],pa,?_⟩
      intro b hb pb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Nat.le_of_not_ge (fun u => e ⟨pb,u⟩)
      exact top b hb pb
    obtain ⟨a,ha,pa⟩ := h
    rcases List.mem_cons.mp ha with rfl|ha
    · refine ⟨a,by simp,pa,?_⟩
      intro b hb pb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Nat.le_refl _
      exact False.elim (t ⟨b,hb,pb⟩)
    exact False.elim (t ⟨a,ha,pa⟩)

/-- Greedy interval covering produces equally many mutually incompatible
splits. The recursion skips directly past the chosen sent capacity. -/
theorem reserve_menu {ds : Profiles} {k p l n : Nat}
    (h : CoversReserve ds k p l n) (s : Nat) :
    ∃ xs isplits, Menu ds k p l n s xs ∧
      (∀ i ∈ isplits, s ≤ i ∧ i ≤ n) ∧
      List.Pairwise (Incompatible ds k p l n) isplits ∧
      xs.length = isplits.length := by
  by_cases hs : s ≤ n
  · obtain ⟨a,ha,⟨ap,al⟩,top⟩ := bestRay (Serves k p l n s)
      (fun b => b.sent+b.step*k) (rays ds) ((rays_iff ..).mp (h s hs))
    let t := a.sent+a.step*k+1-p
    have st : s < t := by unfold t; omega
    obtain ⟨xs,js,⟨sub,cov⟩,bounds,pw,len⟩ := reserve_menu h t
    refine ⟨a::xs,s::js,⟨?_,?_⟩,?_,List.pairwise_cons.mpr ⟨?_,pw⟩,by simp [len]⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      exact sub hb
    · intro i lo hi
      by_cases u : t ≤ i
      · obtain ⟨b,hb,v⟩ := cov i u hi
        exact ⟨b,by simp [hb],v⟩
      exact ⟨a,by simp,by unfold Serves; unfold t at u; omega⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      have := bounds i hi
      omega
    · intro j hj b hb bs bj
      have u := top b hb bs
      have v := (bounds j hj).1
      have w := bj.1
      unfold t at v
      omega
  exact ⟨[],[],⟨by simp,fun i lo hi => False.elim (hs (Nat.le_trans lo hi))⟩,
    by simp,by simp,rfl⟩
termination_by n+1-s
decreasing_by omega

/-- Each incompatible split consumes a distinct menu entry. -/
theorem menu_lower_bound {ds : Profiles} {k p l n s : Nat}
    {xs : List BudgetRay} {js : List Nat} (menu : Menu ds k p l n s xs)
    (bounds : ∀ i ∈ js, s ≤ i ∧ i ≤ n)
    (pw : js.Pairwise (Incompatible ds k p l n)) : js.length ≤ xs.length := by
  suffices ∀ ys : List BudgetRay, ys ⊆ rays ds →
      (∀ i ∈ js, ∃ a ∈ ys, Serves k p l n i a) → js.length ≤ ys.length by
    exact this xs menu.1 (fun i hi => menu.2 i (bounds i hi).1 (bounds i hi).2)
  clear bounds menu
  induction js with
  | nil => simp
  | cons i js ih =>
    intro ys sub cov
    obtain ⟨a,ha,ai⟩ := cov i (by simp)
    have ar := sub ha
    obtain ⟨us,vs,rfl⟩ := List.append_of_mem ha
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp pw
    have small : us ++ vs ⊆ us ++ a::vs := by
      intro b hb
      simp only [List.mem_append,List.mem_cons] at hb ⊢
      exact hb.imp_right Or.inr
    have bound := ih tail (us ++ vs) (fun _ hb => sub (small hb)) (by
      intro j hj
      obtain ⟨b,hb,bj⟩ := cov j (by simp [hj])
      have ne : b ≠ a := by
        intro e
        subst b
        exact sep j hj a ar ai bj
      exact ⟨b,by simpa [ne] using hb,bj⟩)
    simp only [List.length_append,List.length_cons] at bound ⊢
    omega

end Pebbling.Layer

namespace Pebbling.Layer

private theorem scoreMax {n a b : Nat} : n < max a b ↔ n < a ∨ n < b := by omega
private theorem scoreMin {n a b : Nat} : n < min a b ↔ n < a ∧ n < b := by omega

private def bestScore (f : BudgetRay → Nat) (xs : List BudgetRay) :=
  (xs.map f).foldr Nat.max 0

private theorem bestScore_spec (f : BudgetRay → Nat) (xs : List BudgetRay) (n : Nat) :
    n < bestScore f xs ↔ ∃ a ∈ xs, n < f a := by
  induction xs with
  | nil => simp [bestScore]
  | cons a xs ih =>
    change n < max (f a) (bestScore f xs) ↔ _
    rw [scoreMax, ih]
    simp [or_and_right, exists_or]

/-- First failing total for the suffix starting at split s with h choices.
Totals below s have an empty suffix. -/
def menuLimit (ds : Profiles) (k p l : Nat) : Nat → Nat → Nat
  | 0, s => s
  | h+1, s => max s (bestScore (fun a =>
      if p+s ≤ a.sent+a.step*k ∧ l ≤ a.loss+a.step*k then
        min (s+(a.loss+a.step*k-l)+1)
          (menuLimit ds k p l h (a.sent+a.step*k+1-p))
      else 0) (rays ds))

theorem menuLimit_spec (ds : Profiles) (k p l h s n : Nat) :
    n < menuLimit ds k p l h s ↔
      ∃ xs, Menu ds k p l n s xs ∧ xs.length ≤ h := by
  induction h generalizing s with
  | zero =>
    rw [menuLimit]
    constructor
    · intro e
      exact ⟨[],⟨by simp,fun i lo hi => by omega⟩,by simp⟩
    rintro ⟨xs,m,len⟩
    have : xs = [] := by simpa using len
    subst xs
    apply Nat.lt_of_not_ge
    intro le
    simpa using m.2 s (Nat.le_refl _) le
  | succ h ih =>
    rw [menuLimit,scoreMax,bestScore_spec]
    constructor
    · rintro (small | ⟨a,ha,score⟩)
      · exact ⟨[],⟨by simp,fun i lo hi => by omega⟩,by simp⟩
      split at score
      · obtain ⟨left,right⟩ := scoreMin.mp score
        obtain ⟨xs,⟨sub,cov⟩,len⟩ := (ih _).mp right
        refine ⟨a::xs,⟨?_,?_⟩,by simpa using len⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · exact ha
          exact sub hb
        intro i lo hi
        by_cases e : p+i ≤ a.sent+a.step*k
        · exact ⟨a,by simp,by unfold Serves; omega⟩
        obtain ⟨b,hb,ok⟩ := cov i (by omega) hi
        exact ⟨b,by simp [hb],ok⟩
      · omega
    rintro ⟨xs,⟨sub,cov⟩,len⟩
    by_cases small : n < s
    · exact Or.inl small
    obtain ⟨a,ha,ap,al⟩ := cov s (Nat.le_refl _) (by omega)
    refine Or.inr ⟨a,sub ha,?_⟩
    rw [ite_eq_left (And.intro ap (show l ≤ a.loss+a.step*k by omega)),scoreMin]
    refine ⟨by omega,(ih _).mpr ?_⟩
    obtain ⟨us,vs,rfl⟩ := List.append_of_mem ha
    refine ⟨us ++ vs,⟨?_,?_⟩,?_⟩
    · intro b hb
      apply sub
      simp only [List.mem_append,List.mem_cons] at hb ⊢
      exact hb.imp_right Or.inr
    · intro i lo hi
      obtain ⟨b,hb,ok⟩ := cov i (by omega) hi
      have ne : b ≠ a := by
        intro eq
        subst b
        have := ok.1
        omega
      exact ⟨b,by simpa [ne] using hb,ok⟩
    · simp only [List.length_append,List.length_cons] at len ⊢
      omega

end Pebbling.Layer

namespace Pebbling.Layer

/-- The first ray covers split zero, the second covers split n, and the
last inequality excludes an integer gap between their intervals. -/
def Bridge (k p l n : Nat) (a b : BudgetRay) : Prop :=
  Serves k p l n 0 a ∧ Serves k p l n n b ∧
  p+l+n ≤ a.sent+a.step*k + (b.loss+b.step*k) + 1

theorem bridge_menu {ds : Profiles} {k p l n : Nat} {a b : BudgetRay}
    (ha : a ∈ rays ds) (hb : b ∈ rays ds) (h : Bridge k p l n a b) :
    Menu ds k p l n 0 [a,b] := by
  refine ⟨by simp [List.cons_subset, ha, hb], ?_⟩
  intro i _ hi
  unfold Bridge Serves at h
  by_cases e : p+i ≤ a.sent+a.step*k
  · exact ⟨a, by simp, by unfold Serves; omega⟩
  · exact ⟨b, by simp, by unfold Serves; omega⟩

theorem two_choice_iff (ds : Profiles) (k p l n : Nat) :
    n < menuLimit ds k p l 2 0 ↔
      ∃ a ∈ rays ds, ∃ b ∈ rays ds, Bridge k p l n a b := by
  rw [menuLimit_spec]
  constructor
  · rintro ⟨xs,⟨sub,cov⟩,len⟩
    obtain ⟨a,ha,left⟩ := cov 0 (by omega) (by omega)
    by_cases full : p+n ≤ a.sent+a.step*k
    · exact ⟨a,sub ha,a,sub ha,by unfold Serves at left; unfold Bridge Serves; omega⟩
    let i := a.sent+a.step*k+1-p
    unfold Serves at left
    have hi : i ≤ n := by unfold i; omega
    obtain ⟨b,hb,mid⟩ := cov i (by omega) hi
    obtain ⟨c,hc,right⟩ := cov n (by omega) (by omega)
    unfold Serves at mid right
    have ab : a ≠ b := by intro e; subst b; unfold i at mid; omega
    have ac : a ≠ c := by intro e; subst c; omega
    have bc : b = c := by
      obtain ⟨us,vs,rfl⟩ := List.append_of_mem ha
      have one : (us ++ vs).length ≤ 1 := by
        simp only [List.length_append,List.length_cons] at len ⊢
        omega
      have bm : b ∈ us ++ vs := by simpa [Ne.symm ab] using hb
      have cm : c ∈ us ++ vs := by simpa [Ne.symm ac] using hc
      generalize us ++ vs = ys at one bm cm
      match ys with
      | [] => simp at bm
      | [z] => simp at bm cm; exact bm.trans cm.symm
      | _::_::_ => simp at one
    subst c
    exact ⟨a,sub ha,b,sub hb,by unfold Bridge Serves; unfold i at mid; omega⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨[a,b],bridge_menu ha hb h,by simp⟩

/-- Once a bridge reaches a global coordinate bound, every larger menu
has the same first failure, including menus using slower rays. -/
theorem bridge_saturation {ds : Profiles} {k p l n : Nat} {a b : BudgetRay}
    (ha : a ∈ rays ds) (hb : b ∈ rays ds) (h : Bridge k p l n a b)
    (cap : (∀ c ∈ rays ds, c.sent+c.step*k ≤ p+n) ∨
           (∀ c ∈ rays ds, c.loss+c.step*k ≤ l+n))
    (m : Nat) (hm : 2 ≤ m) : menuLimit ds k p l m 0 = n+1 := by
  have lo := (menuLimit_spec ds k p l m 0 n).mpr
    ⟨[a,b],bridge_menu ha hb h,by simpa using hm⟩
  suffices ¬ n+1 < menuLimit ds k p l m 0 by omega
  intro bad
  obtain ⟨xs,⟨sub,cov⟩,_⟩ := (menuLimit_spec ds k p l m 0 (n+1)).mp bad
  rcases cap with x | y
  · obtain ⟨c,hc,e⟩ := cov (n+1) (by omega) (by omega)
    have := x c (sub hc)
    unfold Serves at e
    omega
  · obtain ⟨c,hc,e⟩ := cov 0 (by omega) (by omega)
    have := y c (sub hc)
    unfold Serves at e
    omega

end Pebbling.Layer
