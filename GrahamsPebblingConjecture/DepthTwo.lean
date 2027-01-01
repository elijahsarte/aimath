import Init

namespace DepthTwo

inductive Fits : List Nat → List Nat → Prop where
  | nil : Fits [] []
  | cons {a b : Nat} {as bs : List Nat} : a ≤ b → Fits as bs → Fits (a :: as) (b :: bs)

/-- K is the total threshold of the child fibers. -/
theorem directOrPairs {n K full children pairs : Nat}
    (capacity : full ≤ n + pairs) (heavy : (K + 2*n) + pairs < full + children) :
    K + n < children := by omega

theorem reserveChild {n K b children t : Nat}
    (small : b ≤ n + t) (limit : t ≤ n)
    (heavy : K + 2*n + t < b + children) :
    let take := n + 2*t - b
    K + take < children ∧ n + 2*t ≤ b + take ∧
      n ≤ b + take - 2*t := by
  dsimp
  omega

theorem reserveCenter {n mass charge t : Nat}
    (support : 2*charge ≤ mass + n) (large : n + t < charge) :
    t ≤ mass - charge ∧ n < charge - t := by omega

/-- Allocate the transfers greedily and keep a branch with strict slack. -/
theorem allocate (xs : List Nat) (q : Nat) (h : q < xs.sum) :
    ∃ ys : List Nat, Fits ys xs ∧ ys.sum = q ∧
      ∃ i : Nat, ys[i]?.getD 0 < xs[i]?.getD 0 := by
  induction xs generalizing q with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.sum_cons] at h
    by_cases lt : q < x
    · have zero : Fits (xs.map fun _ => 0) xs ∧
          (xs.map fun _ => (0 : Nat)).sum = 0 := by
        clear ih h
        induction xs with
        | nil => exact ⟨.nil, rfl⟩
        | cons a as step =>
          exact ⟨.cons (Nat.zero_le a) step.1, by simp [step.2]⟩
      exact ⟨q :: xs.map (fun _ => 0), .cons (Nat.le_of_lt lt) zero.1,
        by simp [zero.2], 0, by simpa using lt⟩
    · obtain ⟨ys, fit, total, i, slack⟩ := ih (q-x) (by omega)
      exact ⟨x :: ys, .cons (Nat.le_refl x) fit,
        by rw [List.sum_cons, total]; omega, i+1, by simpa using slack⟩

/-- Each branch records its charge and its threshold. -/
def excess (x : Nat × Nat) := x.1 - x.2

theorem chargeBound (xs : List (Nat × Nat)) :
    (xs.map Prod.fst).sum ≤ (xs.map Prod.snd).sum + (xs.map excess).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, excess] at *
    omega

theorem twoDeliveryBudget (xs : List (Nat × Nat)) (n mass a : Nat)
    (support : a ≤ mass) (small : a ≤ n)
    (heavy : n + (xs.map Prod.snd).sum < a + (xs.map Prod.fst).sum) :
    ∃ ys : List Nat, Fits ys (xs.map excess) ∧ ys.sum = n - mass ∧
      ∃ i : Nat, ys[i]?.getD 0 < (xs.map excess)[i]?.getD 0 := by
  apply allocate
  have := chargeBound xs
  omega

/-- The reserved branch actually has charge above its cost plus its
allocation. Every individual transfer count is bounded by n. -/
theorem reserveWitness (xs : List (Nat × Nat)) (ys : List Nat) (n : Nat)
    (budget : ys.sum ≤ n) (i : Nat)
    (slack : ys[i]?.getD 0 < (xs.map excess)[i]?.getD 0) :
    ∃ x ∈ xs, xs[i]? = some x ∧ ys[i]?.getD 0 ≤ n ∧
      x.2 + ys[i]?.getD 0 < x.1 := by
  induction xs generalizing ys i with
  | nil => simp at slack
  | cons x xs ih =>
    cases i with
    | zero =>
      refine ⟨x, by simp, by simp, ?_⟩
      cases ys <;> simp [excess] at slack budget ⊢ <;> omega
    | succ i =>
      cases ys with
      | nil =>
        obtain ⟨z, hz, rest⟩ := ih [] budget i (by simpa using slack)
        exact ⟨z, List.mem_cons_of_mem _ hz, by simpa using rest⟩
      | cons y ys =>
        simp only [List.sum_cons] at budget
        obtain ⟨z, hz, rest⟩ := ih ys (by omega) i (by simpa using slack)
        exact ⟨z, List.mem_cons_of_mem _ hz, by simpa using rest⟩

/-- Realize a strict deep-branch budget. The first alternative
uses only center pairs. In the second the child transfers fit
within available pairs and leave a child reserve. -/
theorem deepPlan {n K mass b children pairs t : Nat}
    (charge : b ≤ mass) (support : 2*b ≤ mass+n)
    (available : children ≤ K+pairs) (limit : t ≤ n)
    (heavy : K+2*n+t < b+children) :
    (t ≤ mass-b ∧ n < b-t) ∨
    ∃ take ≤ pairs, K < children-take ∧ n+2*t ≤ mass+take ∧
      n ≤ mass+take-2*t := by
  by_cases large : n+t < b
  · exact Or.inl (reserveCenter support large)
  · have h := reserveChild (Nat.le_of_not_gt large) limit heavy
    right
    refine ⟨n+2*t-b, ?_⟩
    dsimp at h
    omega

theorem reservedAllocation (xs : List (Nat × Nat)) (n mass a : Nat)
    (support : a ≤ mass) (small : a ≤ n)
    (heavy : n + (xs.map Prod.snd).sum < a + (xs.map Prod.fst).sum) :
    ∃ ys : List Nat, Fits ys (xs.map excess) ∧ ys.sum = n-mass ∧
      ∃ i : Nat, ∃ x ∈ xs, xs[i]? = some x ∧ ys[i]?.getD 0 ≤ n ∧
        x.2 + ys[i]?.getD 0 < x.1 := by
  obtain ⟨ys, fit, total, i, slack⟩ :=
    twoDeliveryBudget xs n mass a support small heavy
  exact ⟨ys, fit, total, i, reserveWitness xs ys n (by omega) i slack⟩

/-- A full sweep supplies the non-reserved transfers. -/
theorem sweepCapacity {mass b children K incoming pairs n : Nat}
    (charge : b ≤ mass) (sweep : children ≤ K + incoming)
    (support : mass + incoming ≤ n + pairs) :
    excess (b + children, K + 2*n) ≤ pairs := by
  simp only [excess]
  omega

/-- For one delivery an exact allocation suffices, even when every
branch must exhaust its available pairs. -/
theorem allocateExact (xs : List Nat) (q : Nat) (h : q ≤ xs.sum) :
    ∃ ys, Fits ys xs ∧ ys.sum = q := by
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · refine ⟨xs, ?_, eq.symm⟩
    clear h eq
    induction xs with
    | nil => exact .nil
    | cons a as ih => exact .cons (Nat.le_refl a) ih
  · obtain ⟨ys, fit, total, _⟩ := allocate xs q lt
    exact ⟨ys, fit, total⟩

theorem oneDeliveryBudget (xs : List (Nat × Nat)) (n mass : Nat)
    (heavy : n + (xs.map Prod.snd).sum ≤ mass + (xs.map Prod.fst).sum) :
    ∃ ys, Fits ys (xs.map excess) ∧ ys.sum = n-mass := by
  apply allocateExact
  have := chargeBound xs
  omega

theorem Fits.trans {xs ys zs : List Nat} (a : Fits xs ys) (b : Fits ys zs) :
    Fits xs zs := by
  induction a generalizing zs with
  | nil => cases b; exact .nil
  | cons h _ ih =>
    cases b with
    | cons k rest => exact .cons (Nat.le_trans h k) (ih rest)

/-- One common list of available pair counts realizes the required
allocation. The strict case keeps the same reserved branch index. -/
theorem realizedBudget (xs : List (Nat × Nat)) (pairs : List Nat)
    (n mass a : Nat) (capacity : Fits (xs.map excess) pairs)
    (support : a ≤ mass) (small : a ≤ n)
    (heavy : n + (xs.map Prod.snd).sum < a + (xs.map Prod.fst).sum) :
    ∃ ys : List Nat, Fits ys pairs ∧ ys.sum = n-mass ∧
      ∃ i : Nat, ∃ x ∈ xs, xs[i]? = some x ∧ ys[i]?.getD 0 ≤ n ∧
        x.2 + ys[i]?.getD 0 < x.1 := by
  obtain ⟨ys, fit, total, witness⟩ := reservedAllocation xs n mass a support small heavy
  exact ⟨ys, fit.trans capacity, total, witness⟩

structure DeepBranch (n : Nat) where
  mass : Nat
  charge : Nat
  children : Nat
  threshold : Nat
  incoming : Nat
  pairs : Nat
  charged : charge ≤ mass
  support : 2*charge ≤ mass+n
  sweep : children ≤ threshold+incoming
  swept : mass+incoming ≤ n+pairs

def DeepBranch.entry {n : Nat} (x : DeepBranch n) :=
  (x.charge+x.children, x.threshold+2*n)

theorem deepCapacity {n : Nat} (xs : List (DeepBranch n)) :
    Fits ((xs.map DeepBranch.entry).map excess) (xs.map DeepBranch.pairs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (sweepCapacity x.charged x.sweep x.swept) ih

theorem deepAllocation {n mass a : Nat} (xs : List (DeepBranch n))
    (support : a ≤ mass) (small : a ≤ n)
    (heavy : n + ((xs.map DeepBranch.entry).map Prod.snd).sum <
      a + ((xs.map DeepBranch.entry).map Prod.fst).sum) :
    ∃ ys : List Nat, Fits ys (xs.map DeepBranch.pairs) ∧ ys.sum = n-mass ∧
      ∃ i : Nat, ∃ x ∈ xs, xs[i]? = some x ∧
        (let t := ys[i]?.getD 0
         (t ≤ x.mass-x.charge ∧ n < x.charge-t) ∨
         ∃ take ≤ x.incoming, x.threshold < x.children-take ∧
           n+2*t ≤ x.mass+take ∧ n ≤ x.mass+take-2*t) := by
  obtain ⟨ys, fit, total, i, z, _, atIndex, limit, slack⟩ :=
    realizedBudget _ _ n mass a (deepCapacity xs) support small heavy
  rw [List.getElem?_map] at atIndex
  cases hx : xs[i]? with
  | none => simp [hx] at atIndex
  | some x =>
    simp [hx] at atIndex
    subst z
    refine ⟨ys, fit, total, i, x, List.mem_of_getElem? hx, hx, ?_⟩
    exact deepPlan x.charged x.support x.sweep limit slack

inductive Branch (n : Nat) where
  | leaf (mass charge : Nat) (support : 2*charge ≤ mass+n)
  | deep (x : DeepBranch n)

namespace Branch

variable {n : Nat}

def entry : Branch n → Nat × Nat
  | .leaf _ b _ => (b,n)
  | .deep x => x.entry

def pairs : Branch n → Nat
  | .leaf m b _ => m-b
  | .deep x => x.pairs

def reserve (t : Nat) : Branch n → Prop
  | .leaf m b _ => t ≤ m-b ∧ n < b-t
  | .deep x =>
    (t ≤ x.mass-x.charge ∧ n < x.charge-t) ∨
    ∃ take ≤ x.incoming, x.threshold < x.children-take ∧
      n+2*t ≤ x.mass+take ∧ n ≤ x.mass+take-2*t

theorem capacity (xs : List (Branch n)) :
    Fits ((xs.map entry).map excess) (xs.map pairs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine Fits.cons ?_ ih
    cases x with
    | leaf m b h => simp only [entry, excess, pairs]; omega
    | deep x => exact sweepCapacity x.charged x.sweep x.swept

theorem allocation {mass a : Nat} (xs : List (Branch n))
    (support : a ≤ mass) (small : a ≤ n)
    (heavy : n + ((xs.map entry).map Prod.snd).sum <
      a + ((xs.map entry).map Prod.fst).sum) :
    ∃ ys : List Nat, Fits ys (xs.map pairs) ∧ ys.sum = n-mass ∧
      ∃ i : Nat, ∃ x ∈ xs, xs[i]? = some x ∧ reserve (ys[i]?.getD 0) x := by
  obtain ⟨ys, fit, total, i, z, _, atIndex, limit, slack⟩ :=
    realizedBudget _ _ n mass a (capacity xs) support small heavy
  rw [List.getElem?_map] at atIndex
  cases hx : xs[i]? with
  | none => simp [hx] at atIndex
  | some x =>
    simp [hx] at atIndex
    subst z
    refine ⟨ys, fit, total, i, x, List.mem_of_getElem? hx, hx, ?_⟩
    cases x with
    | leaf m b h => simp only [entry, reserve] at *; omega
    | deep x => exact deepPlan x.charged x.support x.sweep limit slack

def original : Branch n → Nat
  | .leaf m _ _ => m
  | .deep x => x.mass+x.incoming+x.children

def direct : Branch n → Prop
  | .leaf _ b _ => n < b
  | .deep x => n < x.charge ∨ ∃ take ≤ x.incoming,
      n ≤ x.mass+take ∧ x.threshold < x.children-take

theorem massCapacity (x : Branch n) (blocked : ¬ direct x) :
    original x ≤ (entry x).2 + pairs x := by
  cases x with
  | leaf m b h => simp only [original, entry, pairs, direct] at *; omega
  | deep x =>
    simp only [direct] at blocked
    simp only [original, entry, DeepBranch.entry, pairs]
    have := x.swept
    have := x.sweep
    by_cases high : x.threshold+n < x.children
    · exact False.elim (blocked (.inr ⟨n-x.mass, by omega, by omega, by omega⟩))
    · omega

theorem massSum (xs : List (Branch n)) (blocked : ∀ x ∈ xs, ¬ direct x) :
    (xs.map original).sum ≤ ((xs.map entry).map Prod.snd).sum +
      (xs.map pairs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := massCapacity x (blocked x (by simp))
    have tail := ih (fun y hy => blocked y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem oneAllocation (xs : List (Branch n)) (mass : Nat)
    (heavy : n + ((xs.map entry).map Prod.snd).sum ≤ mass + (xs.map original).sum) :
    (∃ x ∈ xs, direct x) ∨
      ∃ ys, Fits ys (xs.map pairs) ∧ ys.sum = n-mass := by
  by_cases found : ∃ x ∈ xs, direct x
  · exact Or.inl found
  · have bound := massSum xs (fun x hx h => found ⟨x,hx,h⟩)
    exact Or.inr (allocateExact _ _ (by omega))

theorem reserveDown {x : Branch n} {s t : Nat} (le : s ≤ t)
    (h : reserve t x) : reserve s x := by
  cases x with
  | leaf m b hs => simp only [reserve] at *; omega
  | deep x =>
    simp only [reserve] at *
    rcases h with h | ⟨take, cap, left, full, rem⟩
    · left; omega
    · exact Or.inr ⟨take, cap, left, by omega, by omega⟩

theorem reserveDirect {x : Branch n} {t : Nat} (h : reserve t x) : direct x := by
  have zero := reserveDown (Nat.zero_le t) h
  cases x with
  | leaf m b hs => simp only [reserve, direct] at *; omega
  | deep x =>
    simp only [reserve, direct] at *
    rcases zero with center | ⟨take, cap, left, full, rem⟩
    · left; omega
    · exact Or.inr ⟨take, cap, by omega, left⟩

/-- Eliminate the child transfer variable, retaining a canonical
minimum transfer whenever the center alone cannot deliver. -/
theorem deepReserveIff (x : DeepBranch n) (t : Nat) :
    reserve t (.deep x) ↔
    (t ≤ x.mass-x.charge ∧ n+t < x.charge) ∨
    (n+2*t-x.mass ≤ x.incoming ∧
     x.threshold+(n+2*t-x.mass) < x.children) := by
  simp only [reserve]
  constructor
  · rintro (h | ⟨take, cap, left, full, rem⟩)
    · left; omega
    · right; omega
  · rintro (h | h)
    · left; omega
    · exact Or.inr ⟨n+2*t-x.mass, by omega, by omega, by omega, by omega⟩

theorem directIff (x : Branch n) : direct x ↔ reserve 0 x := by
  refine ⟨?_, reserveDirect⟩
  cases x with
  | leaf m b h => simp [direct, reserve]
  | deep x =>
    simp only [direct, reserve]
    rintro (h | ⟨take, cap, left, full⟩)
    · left; omega
    · exact Or.inr ⟨take, cap, full, by omega, by omega⟩

theorem reserveDeficit (x : DeepBranch n) (t : Nat) :
    ∀ take : Nat, n ≤ x.mass+take-2*t → 0 < n → n+2*t-x.mass ≤ take := by
  intro take remaining positive
  omega

/-- Number of nonnegative transfer counts preserving direct delivery. -/
def slots : Branch n → Nat
  | .leaf m b _ => min (m-b+1) (b-n)
  | .deep x =>
    let center := min (x.mass-x.charge+1) (x.charge-n)
    let usable := min x.incoming (x.children-x.threshold-1)
    let child := if x.threshold < x.children ∧ n ≤ x.mass+usable
      then (x.mass+usable-n)/2+1 else 0
    max center child

theorem slotsIff (x : Branch n) (t : Nat) :
    reserve t x ↔ t < slots x := by
  cases x with
  | leaf m b h => simp only [reserve, slots]; omega
  | deep x =>
    rw [deepReserveIff]
    simp only [slots]
    split <;> omega

theorem directSlots (x : Branch n) : direct x ↔ 0 < slots x := by
  rw [directIff, slotsIff]

theorem jointLimit (x : Branch n) (t : Nat) :
    (t ≤ pairs x ∧ reserve t x) ↔ t < min (pairs x+1) (slots x) := by
  rw [slotsIff]
  omega

def freePairs (x : Branch n) := min (pairs x) (slots x - 1)

/-- Total transfers achievable while keeping a reserve on every branch. -/
theorem simultaneous (xs : List (Branch n)) (q : Nat) :
    (∃ ts : List Nat, ts.sum = q ∧ Fits ts (xs.map pairs) ∧
      Fits (ts.map Nat.succ) (xs.map slots)) ↔
    (∀ x ∈ xs, direct x) ∧ q ≤ (xs.map freePairs).sum := by
  induction xs generalizing q with
  | nil =>
    constructor
    · rintro ⟨ts, eq, h, _⟩
      cases h
      simp_all
    · simp
      intro h
      exact ⟨[], by simp [h], .nil, .nil⟩
  | cons x xs ih =>
    simp only [directSlots] at ih
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons, directSlots]
    constructor
    · rintro ⟨ts, eq, h, k⟩
      cases h with
      | cons a b =>
        cases k with
        | cons c d =>
          obtain ⟨e, f⟩ := (ih _).mp ⟨_, rfl, b, d⟩
          simp only [List.sum_cons] at eq
          unfold freePairs at *
          exact ⟨⟨by omega, e⟩, by omega⟩
    · rintro ⟨⟨hx, hs⟩, hq⟩
      obtain ⟨ts, eq, a, b⟩ := (ih (q - freePairs x)).mpr ⟨hs, by omega⟩
      refine ⟨min q (freePairs x) :: ts, ?_, .cons ?_ a, .cons ?_ b⟩
      all_goals simp only [List.sum_cons, freePairs] at * <;> omega

/-- Exact cost in available pairs of preserving a reserve everywhere. -/
def loss (x : Branch n) := pairs x - (slots x - 1)

theorem reserveCost (xs : List (Branch n)) :
    (xs.map freePairs).sum + (xs.map loss).sum = (xs.map pairs).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have point : freePairs x + loss x = pairs x := by
      unfold freePairs loss
      omega
    omega

theorem reserveBudget (xs : List (Branch n)) (q : Nat) :
    (∃ ts : List Nat, ts.sum = q ∧ Fits ts (xs.map pairs) ∧
      Fits (ts.map Nat.succ) (xs.map slots)) ↔
    (∀ x ∈ xs, direct x) ∧ q + (xs.map loss).sum ≤ (xs.map pairs).sum := by
  rw [simultaneous, ← reserveCost xs]
  simp

/-- Keep reserves on a chosen sublist and use unrestricted transfers elsewhere. -/
theorem partialBudget (protectedXs rest : List (Branch n)) (q : Nat)
    (ready : ∀ x ∈ protectedXs, direct x)
    (budget : q + (protectedXs.map loss).sum ≤
      (protectedXs.map pairs).sum + (rest.map pairs).sum) :
    ∃ ts us : List Nat, ts.sum + us.sum = q ∧
      Fits ts (protectedXs.map pairs) ∧ Fits (ts.map Nat.succ) (protectedXs.map slots) ∧
      Fits us (rest.map pairs) := by
  let r := min q (rest.map pairs).sum
  obtain ⟨us, hu, eu⟩ := allocateExact (rest.map pairs) r (Nat.min_le_right _ _)
  have h := reserveCost protectedXs
  obtain ⟨ts, et, ht, hs⟩ := (reserveBudget protectedXs (q-r)).mpr
    ⟨ready, by unfold r; omega⟩
  exact ⟨ts, us, by unfold r at *; omega, ht, hs, hu⟩

private theorem fitsSum {a b : List Nat} (h : Fits a b) : a.sum ≤ b.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons h _ ih => simp only [List.sum_cons]; omega

theorem partialBudgetIff (xs ys : List (Branch n)) (q : Nat) :
    (∃ ts us : List Nat, ts.sum + us.sum = q ∧
      Fits ts (xs.map pairs) ∧ Fits (ts.map Nat.succ) (xs.map slots) ∧
      Fits us (ys.map pairs)) ↔
    (∀ x ∈ xs, direct x) ∧ q + (xs.map loss).sum ≤
      (xs.map pairs).sum + (ys.map pairs).sum := by
  constructor
  · rintro ⟨ts, us, eq, ht, hs, hu⟩
    obtain ⟨ready, cap⟩ := (reserveBudget xs ts.sum).mp ⟨ts, rfl, ht, hs⟩
    have free := fitsSum hu
    exact ⟨ready, by omega⟩
  · rintro ⟨ready, budget⟩
    exact partialBudget xs ys q ready budget

/-- Exact interval of possible protected contributions at fixed total q. -/
theorem splitBudget (xs ys : List (Branch n)) (q r : Nat) :
    (∃ ts us : List Nat, ts.sum = r ∧ ts.sum + us.sum = q ∧
      Fits ts (xs.map pairs) ∧ Fits (ts.map Nat.succ) (xs.map slots) ∧
      Fits us (ys.map pairs)) ↔
    (∀ x ∈ xs, direct x) ∧ q - (ys.map pairs).sum ≤ r ∧
      r ≤ min q (xs.map freePairs).sum := by
  constructor
  · rintro ⟨ts, us, hr, eq, ht, hs, hu⟩
    obtain ⟨ready, cap⟩ := (simultaneous xs r).mp ⟨ts, hr, ht, hs⟩
    have free := fitsSum hu
    exact ⟨ready, by omega⟩
  · rintro ⟨ready, lo, hi⟩
    obtain ⟨ts, hr, ht, hs⟩ := (simultaneous xs r).mpr ⟨ready, by omega⟩
    obtain ⟨us, hu, eu⟩ := allocateExact (ys.map pairs) (q-r) (by omega)
    exact ⟨ts, us, hr, by omega, ht, hs, hu⟩

theorem boundedSplit (xs ys : List (Branch n)) (q lo hi : Nat) :
    (∃ ts us : List Nat, lo ≤ ts.sum ∧ ts.sum ≤ hi ∧ ts.sum + us.sum = q ∧
      Fits ts (xs.map pairs) ∧ Fits (ts.map Nat.succ) (xs.map slots) ∧
      Fits us (ys.map pairs)) ↔
    (∀ x ∈ xs, direct x) ∧ max lo (q - (ys.map pairs).sum) ≤
      min hi (min q (xs.map freePairs).sum) := by
  constructor
  · rintro ⟨ts,us,l,h,eq,ht,hs,hu⟩
    obtain ⟨ready,a,b⟩ := (splitBudget xs ys q ts.sum).mp ⟨ts,us,rfl,eq,ht,hs,hu⟩
    exact ⟨ready, by omega⟩
  · rintro ⟨ready,cap⟩
    obtain ⟨ts,us,eq,rest⟩ := (splitBudget xs ys q (max lo (q-(ys.map pairs).sum))).mpr
      ⟨ready, by omega⟩
    exact ⟨ts,us,by omega,by omega,rest⟩

/-- Exact simultaneous feasibility when both groups have quotas. -/
theorem twoQuotas (xs ys : List (Branch n)) (q a b c d : Nat) :
    (∃ ts us : List Nat, a ≤ ts.sum ∧ ts.sum ≤ b ∧
      c ≤ us.sum ∧ us.sum ≤ d ∧ ts.sum + us.sum = q ∧
      Fits ts (xs.map pairs) ∧ Fits (ts.map Nat.succ) (xs.map slots) ∧
      Fits us (ys.map pairs)) ↔
    (∀ x ∈ xs, direct x) ∧ c ≤ q ∧
      max a (q - min d (ys.map pairs).sum) ≤
        min b (min (q-c) (xs.map freePairs).sum) := by
  constructor
  · rintro ⟨ts,us,l,h,i,j,eq,ht,hs,hu⟩
    obtain ⟨ready,u,v⟩ := (splitBudget xs ys q ts.sum).mp ⟨ts,us,rfl,eq,ht,hs,hu⟩
    exact ⟨ready, by omega⟩
  · rintro ⟨ready,h,cap⟩
    obtain ⟨ts,us,l,u,eq,rest⟩ :=
      (boundedSplit xs ys q (max a (q-d)) (min b (q-c))).mpr ⟨ready, by omega⟩
    exact ⟨ts,us,by omega,by omega,by omega,by omega,eq,rest⟩

/-- Feasible totals form the sum of the two capacity-truncated intervals. -/
theorem quotaTotals (xs ys : List (Branch n)) (q a b c d : Nat) :
    (∃ ts us : List Nat, a ≤ ts.sum ∧ ts.sum ≤ b ∧
      c ≤ us.sum ∧ us.sum ≤ d ∧ ts.sum + us.sum = q ∧
      Fits ts (xs.map pairs) ∧ Fits (ts.map Nat.succ) (xs.map slots) ∧
      Fits us (ys.map pairs)) ↔
    (∀ x ∈ xs, direct x) ∧
      a ≤ min b (xs.map freePairs).sum ∧ c ≤ min d (ys.map pairs).sum ∧
      a+c ≤ q ∧ q ≤ min b (xs.map freePairs).sum + min d (ys.map pairs).sum := by
  rw [twoQuotas]
  apply and_congr_right
  intro _
  omega

/-- Exact aggregation of any number of nonempty quota intervals. -/
theorem manyQuotas (lo hi : List Nat) (valid : Fits lo hi) (q : Nat) :
    (∃ ts, Fits lo ts ∧ Fits ts hi ∧ ts.sum = q) ↔
    lo.sum ≤ q ∧ q ≤ hi.sum := by
  constructor
  · rintro ⟨ts,h,k,rfl⟩
    exact ⟨fitsSum h, fitsSum k⟩
  · induction valid generalizing q with
    | nil =>
      intro h
      exact ⟨[], .nil, .nil, by simp only [List.sum_nil] at h ⊢; omega⟩
    | @cons a b xs ys ab rest ih =>
      simp only [List.sum_cons]
      rintro ⟨l,u⟩
      have h := fitsSum rest
      let x := max a (q-ys.sum)
      obtain ⟨ts,lt,ht,eq⟩ := ih (q-x) (by unfold x; omega)
      refine ⟨x::ts, .cons ?_ lt, .cons ?_ ht, ?_⟩
      all_goals simp only [List.sum_cons, x] at * <;> omega

/-- Two ordered targets admit nested allocations exactly when both
lie between the sums of the lower and upper quotas. -/
theorem nestedQuotas (lo hi : List Nat) (valid : Fits lo hi) (q r : Nat) :
    (∃ xs ys, Fits lo xs ∧ Fits xs ys ∧ Fits ys hi ∧
      xs.sum = q ∧ ys.sum = r) ↔ lo.sum ≤ q ∧ q ≤ r ∧ r ≤ hi.sum := by
  constructor
  · rintro ⟨xs,ys,a,b,c,rfl,rfl⟩
    exact ⟨fitsSum a, fitsSum b, fitsSum c⟩
  · rintro ⟨l,h,u⟩
    obtain ⟨xs,a,b,eq⟩ := (manyQuotas lo hi valid q).mpr ⟨l,by omega⟩
    obtain ⟨ys,c,d,er⟩ := (manyQuotas xs hi b r).mpr ⟨by omega,u⟩
    exact ⟨xs,ys,a,c,d,eq,er⟩

/-- A sequence of allocations in which no transfer is withdrawn. -/
inductive Schedule (hi : List Nat) : List Nat → List Nat → Prop where
  | done {xs} : Fits xs hi → Schedule hi xs []
  | next {xs ys qs} : Fits xs ys → Schedule hi ys qs →
      Schedule hi xs (ys.sum :: qs)

def orderedTargets (l u : Nat) : List Nat → Prop
  | [] => l ≤ u
  | q :: qs => l ≤ q ∧ orderedTargets q u qs

theorem scheduleIff (lo hi qs : List Nat) (valid : Fits lo hi) :
    Schedule hi lo qs ↔ orderedTargets lo.sum hi.sum qs := by
  constructor
  · intro h
    clear valid
    induction h with
    | done h => exact fitsSum h
    | next h _ ih => exact ⟨fitsSum h, ih⟩
  · intro h
    induction qs generalizing lo with
    | nil => exact .done valid
    | cons q qs ih =>
      have upper : ∀ ts l, orderedTargets l hi.sum ts → l ≤ hi.sum := by
        intro ts
        induction ts with
        | nil => exact fun _ t => t
        | cons x xs step =>
          intro l t
          exact Nat.le_trans t.1 (step x t.2)
      obtain ⟨ys,a,b,eq⟩ := (manyQuotas lo hi valid q).mpr
        ⟨h.1, upper qs q h.2⟩
      have rest := ih ys b (by rw [eq]; exact h.2)
      rw [show q :: qs = ys.sum :: qs by rw [eq]]
      exact .next a rest

/-- No prior compatibility assumption on the quota vectors. -/
theorem scheduleExact (lo hi qs : List Nat) :
    Schedule hi lo qs ↔ Fits lo hi ∧ orderedTargets lo.sum hi.sum qs := by
  constructor
  · intro h
    have valid : Fits lo hi := by
      induction h with
      | done a => exact a
      | next a _ ih => exact a.trans ih
    exact ⟨valid, (scheduleIff lo hi qs valid).mp h⟩
  · rintro ⟨valid, targets⟩
    exact (scheduleIff lo hi qs valid).mpr targets

/-- Splice two schedules at a prescribed intermediate total. -/
theorem scheduleCut (hi lo qs rs : List Nat) (q : Nat) :
    Schedule hi lo (qs ++ q :: rs) ↔
    ∃ mid : List Nat, mid.sum = q ∧ Schedule mid lo qs ∧ Schedule hi mid rs := by
  induction qs generalizing lo with
  | nil =>
    constructor
    · intro h
      cases h with
      | next a b => exact ⟨_,rfl,.done a,b⟩
    · rintro ⟨mid,rfl,h,k⟩
      cases h with
      | done a => exact .next a k
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | next a b =>
        obtain ⟨mid,eq,c,d⟩ := (ih _).mp b
        exact ⟨mid,eq,.next a c,d⟩
    · rintro ⟨mid,eq,h,k⟩
      cases h with
      | next a b => exact .next a ((ih _).mpr ⟨mid,eq,b,k⟩)

/-- At a scheduled target, any compatible allocation with that total
can replace the intermediate allocation if both sides are replanned. -/
theorem scheduleReplace {hi lo qs rs mid : List Nat} {q : Nat}
    (plan : Schedule hi lo (qs ++ q :: rs))
    (a : Fits lo mid) (b : Fits mid hi) (eq : mid.sum = q) :
    Schedule mid lo qs ∧ Schedule hi mid rs := by
  obtain ⟨old,total,l,r⟩ := (scheduleCut hi lo qs rs q).mp plan
  have left := ((scheduleExact lo old qs).mp l).2
  have right := ((scheduleExact old hi rs).mp r).2
  rw [total] at left right
  exact ⟨(scheduleIff lo mid qs a).mpr (by rw [eq]; exact left),
    (scheduleIff mid hi rs b).mpr (by rw [eq]; exact right)⟩

theorem scheduleTwoCuts {hi lo xs ys zs a b : List Nat}
    (plan : Schedule hi lo (xs ++ a.sum :: (ys ++ b.sum :: zs)))
    (l : Fits lo a) (m : Fits a b) (u : Fits b hi) :
    Schedule a lo xs ∧ Schedule b a ys ∧ Schedule hi b zs := by
  obtain ⟨first,rest⟩ := scheduleReplace plan l (m.trans u) rfl
  exact ⟨first, scheduleReplace rest m u rfl⟩

/-- A checkpoint may be inserted precisely when its total separates
the preceding and following targets and its vector respects the quotas. -/
theorem insertCheckpoint (lo hi mid xs ys : List Nat) :
    (Schedule mid lo xs ∧ Schedule hi mid ys) ↔
      Fits lo mid ∧ Fits mid hi ∧
      orderedTargets lo.sum mid.sum xs ∧ orderedTargets mid.sum hi.sum ys := by
  rw [scheduleExact, scheduleExact]
  exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1,h.2.2.1⟩,⟨h.2.1,h.2.2.2⟩⟩⟩

/-- Consecutive schedules can be combined even if the intermediate
quota total is omitted from the requested targets. -/
theorem scheduleJoin {lo mid hi xs ys : List Nat}
    (l : Schedule mid lo xs) (r : Schedule hi mid ys) :
    Schedule hi lo (xs ++ ys) := by
  induction l with
  | done h =>
    obtain ⟨valid,targets⟩ := (scheduleExact _ _ _).mp r
    apply (scheduleIff _ _ _ (h.trans valid)).mpr
    have le := fitsSum h
    cases ys with
    | nil => exact Nat.le_trans le targets
    | cons q qs => exact ⟨Nat.le_trans le targets.1,targets.2⟩
  | next h _ ih => exact .next h ih

theorem scheduleAppend (hi lo xs ys : List Nat) :
    Schedule hi lo (xs ++ ys) ↔
      ∃ mid, Schedule mid lo xs ∧ Schedule hi mid ys := by
  constructor
  · induction xs generalizing lo with
    | nil =>
      intro h
      have refl : ∀ a : List Nat, Fits a a := by
        intro a
        induction a with
        | nil => exact .nil
        | cons x _ ih => exact .cons (Nat.le_refl x) ih
      exact ⟨lo,.done (refl lo),h⟩
    | cons x xs ih =>
      intro h
      cases h with
      | next a b =>
        obtain ⟨mid,l,r⟩ := ih _ b
        exact ⟨mid,.next a l,r⟩
  · rintro ⟨mid,l,r⟩
    exact scheduleJoin l r

/-- Dropping arbitrary checkpoints preserves transfer feasibility. -/
theorem scheduleSublist {hi lo xs ys : List Nat}
    (sub : xs.Sublist ys) (plan : Schedule hi lo ys) : Schedule hi lo xs := by
  induction sub generalizing lo with
  | slnil => exact plan
  | cons _ _ ih =>
    cases plan with
    | next h k => exact scheduleJoin (.done h) (ih k)
  | cons_cons _ _ ih =>
    cases plan with
    | next h k => exact .next h (ih k)

/-- Duplicate consecutive targets can be erased or inserted. -/
theorem scheduleDuplicate (hi lo xs ys : List Nat) (q : Nat) :
    Schedule hi lo (xs ++ q :: q :: ys) ↔ Schedule hi lo (xs ++ q :: ys) := by
  rw [scheduleCut hi lo xs (q :: ys) q, scheduleCut hi lo xs ys q]
  apply exists_congr
  intro mid
  constructor
  · rintro ⟨eq,l,r⟩
    exact ⟨eq,l,scheduleSublist (List.Sublist.cons q (List.Sublist.refl ys)) r⟩
  · rintro ⟨eq,l,r⟩
    have h := (scheduleExact mid hi ys).mp r
    apply And.intro eq
    apply And.intro l
    apply (scheduleIff mid hi _ h.1).mpr
    simp only [orderedTargets, eq]
    exact ⟨Nat.le_refl _, by rw [eq.symm]; exact h.2⟩

/-- Feasible target sequences stay feasible after relaxing both quota vectors. -/
theorem scheduleRelax {lo hi a b qs : List Nat}
    (plan : Schedule hi lo qs) (l : Fits a lo) (u : Fits hi b) :
    Schedule b a qs := by
  have pre : Schedule lo a [] := .done l
  have post : Schedule b hi [] := .done u
  have h := scheduleJoin pre (scheduleJoin plan post)
  simpa using h

/-- The actual terminal quota can always be made the last checkpoint. -/
theorem scheduleTerminal (hi lo qs : List Nat) :
    Schedule hi lo (qs ++ [hi.sum]) ↔ Schedule hi lo qs := by
  constructor
  · intro h
    obtain ⟨mid,l,r⟩ := (scheduleAppend hi lo qs [hi.sum]).mp h
    obtain ⟨valid,_⟩ := (scheduleExact mid hi [hi.sum]).mp r
    simpa using scheduleJoin l (Schedule.done valid)
  · intro h
    have refl : Fits hi hi := by
      clear h
      induction hi with
      | nil => exact .nil
      | cons x _ ih => exact .cons (Nat.le_refl x) ih
    exact scheduleJoin h (.next refl (.done refl))

/-- Equal total mass forces every coordinate of a monotone allocation. -/
theorem fitsRigid {a b : List Nat} (h : Fits a b) (eq : a.sum = b.sum) : a = b := by
  induction h with
  | nil => rfl
  | cons le rest ih =>
    have s := fitsSum rest
    simp only [List.sum_cons] at eq
    rw [List.cons.injEq]
    exact And.intro (by omega) (ih (by omega))

theorem terminalRigid {hi mid : List Nat} (h : Schedule hi mid [hi.sum])
    (eq : mid.sum = hi.sum) : mid = hi :=
  fitsRigid ((scheduleExact mid hi _).mp h).1 eq

/-- Once the full budget has been reached, every later checkpoint
must repeat that total. -/
theorem saturatedTargets (hi : List Nat) (qs : List Nat) :
    Schedule hi hi qs ↔ ∀ q ∈ qs, q = hi.sum := by
  have refl : Fits hi hi := by
    induction hi with
    | nil => exact .nil
    | cons x _ ih => exact .cons (Nat.le_refl x) ih
  rw [scheduleIff hi hi qs refl]
  have upper : ∀ xs l, orderedTargets l hi.sum xs → l ≤ hi.sum := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x _ ih => exact fun _ h => Nat.le_trans h.1 (ih x h.2)
  induction qs with
  | nil => simp [orderedTargets]
  | cons q qs ih =>
    rw [List.forall_mem_cons, orderedTargets]
    constructor
    · rintro ⟨l,rest⟩
      have eq := Nat.le_antisymm (upper qs q rest) l
      rw [eq] at rest
      exact ⟨eq,ih.mp rest⟩
    · rintro ⟨rfl,h⟩
      exact ⟨Nat.le_refl _,ih.mpr h⟩

/-- The first full-budget checkpoint determines the entire suffix. -/
theorem saturatedSuffix (hi lo xs ys : List Nat) :
    Schedule hi lo (xs ++ hi.sum :: ys) ↔
      Schedule hi lo xs ∧ ∀ q ∈ ys, q = hi.sum := by
  rw [scheduleCut]
  constructor
  · rintro ⟨mid,eq,l,r⟩
    have fit := ((scheduleExact mid hi ys).mp r).1
    have e := fitsRigid fit eq
    subst mid
    exact ⟨l,(saturatedTargets hi ys).mp r⟩
  · rintro ⟨l,h⟩
    exact ⟨hi,rfl,l,(saturatedTargets hi ys).mpr h⟩

/-- A scheduled lower-bound total forces all earlier totals to coincide. -/
theorem initialPrefix (hi lo xs ys : List Nat) :
    Schedule hi lo (xs ++ lo.sum :: ys) ↔
      (∀ q ∈ xs, q = lo.sum) ∧ Schedule hi lo ys := by
  rw [scheduleCut]
  constructor
  · rintro ⟨mid,eq,l,r⟩
    have fit := ((scheduleExact lo mid xs).mp l).1
    have e := fitsRigid fit eq.symm
    subst mid
    exact ⟨(saturatedTargets lo xs).mp l,r⟩
  · rintro ⟨h,r⟩
    exact ⟨lo,rfl,(saturatedTargets lo xs).mpr h,r⟩

/-- Equal checkpoint totals force the same allocation throughout the block. -/
theorem constantBlock (hi lo xs ys zs : List Nat) (q : Nat) :
    Schedule hi lo (xs ++ q :: (ys ++ q :: zs)) ↔
      Schedule hi lo (xs ++ q :: zs) ∧ ∀ t ∈ ys, t = q := by
  rw [scheduleCut, scheduleCut hi lo xs zs q]
  constructor
  · rintro ⟨mid,e,l,r⟩
    rw [← e,initialPrefix] at r
    exact ⟨⟨mid,e,l,r.2⟩,by rw [← e]; exact r.1⟩
  · rintro ⟨⟨mid,e,l,r⟩,h⟩
    refine ⟨mid,e,l,?_⟩
    rw [← e,initialPrefix]
    exact ⟨by rw [e]; exact h,r⟩

/-- Feasibility survives coordinatewise interpolation of two target lists
by taking their pointwise minimum and maximum. -/
theorem scheduleEnvelope (hi lo xs ys : List Nat) (len : xs.length = ys.length)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys) :
    Schedule hi lo (List.zipWith min xs ys) ∧
    Schedule hi lo (List.zipWith max xs ys) := by
  have merge : ∀ (as bs : List Nat) (a b : Nat), as.length = bs.length →
      orderedTargets a hi.sum as → orderedTargets b hi.sum bs →
      orderedTargets (min a b) hi.sum (List.zipWith min as bs) ∧
      orderedTargets (max a b) hi.sum (List.zipWith max as bs) := by
    intro as
    induction as with
    | nil =>
      intro bs a b l ha hb
      cases bs <;> simp_all [orderedTargets] <;> omega
    | cons p ps ih =>
      intro bs a b l ha hb
      cases bs with
      | nil => simp at l
      | cons q qs =>
        simp only [List.length_cons, Nat.succ.injEq] at l
        simp only [orderedTargets] at ha hb
        obtain ⟨u,v⟩ := ih qs p q l ha.2 hb.2
        simp only [List.zipWith, orderedTargets]
        exact ⟨⟨by omega,u⟩,⟨by omega,v⟩⟩
  obtain ⟨fit,hx⟩ := (scheduleExact lo hi xs).mp x
  have h := merge xs ys _ _ len hx ((scheduleExact lo hi ys).mp y).2
  simp only [Nat.min_self,Nat.max_self] at h
  exact ⟨(scheduleIff _ _ _ fit).mpr h.1,(scheduleIff _ _ _ fit).mpr h.2⟩

/-- Any coordinatewise monotone operation fixing the two endpoint totals
combines feasible schedules, truncating to the shorter target list. -/
theorem scheduleCombine (hi lo xs ys : List Nat) (f : Nat → Nat → Nat)
    (mono : ∀ a b c d, a ≤ c → b ≤ d → f a b ≤ f c d)
    (lower : f lo.sum lo.sum = lo.sum) (upper : f hi.sum hi.sum = hi.sum)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys) :
    Schedule hi lo (List.zipWith f xs ys) := by
  have bound : ∀ zs a, orderedTargets a hi.sum zs → a ≤ hi.sum := by
    intro zs
    induction zs with
    | nil => exact fun _ h => h
    | cons z zs ih => exact fun _ h => Nat.le_trans h.1 (ih z h.2)
  have merge : ∀ us vs a b, orderedTargets a hi.sum us →
      orderedTargets b hi.sum vs → orderedTargets (f a b) hi.sum (List.zipWith f us vs) := by
    intro us
    induction us with
    | nil =>
      intro vs a b ha hb
      exact Nat.le_trans (mono a b _ _ ha (bound vs b hb)) (Nat.le_of_eq upper)
    | cons p ps ih =>
      intro vs a b ha hb
      cases vs with
      | nil =>
        exact Nat.le_trans (mono a b _ _ (bound _ _ ha) hb) (Nat.le_of_eq upper)
      | cons q qs =>
        exact ⟨mono a b p q ha.1 hb.1, ih qs p q ha.2 hb.2⟩
  obtain ⟨fit,hx⟩ := (scheduleExact lo hi xs).mp x
  have h := merge xs ys _ _ hx ((scheduleExact lo hi ys).mp y).2
  rw [lower] at h
  exact (scheduleIff _ _ _ fit).mpr h

/-- Both integral roundings of the midpoint are feasible schedules. -/
theorem scheduleMidpoints (hi lo xs ys : List Nat)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys) :
    Schedule hi lo (List.zipWith (fun a b => (a+b)/2) xs ys) ∧
    Schedule hi lo (List.zipWith (fun a b => (a+b+1)/2) xs ys) := by
  constructor
  · exact scheduleCombine hi lo xs ys (fun a b => (a+b)/2)
      (by intros; omega) (by omega) (by omega) x y
  · exact scheduleCombine hi lo xs ys (fun a b => (a+b+1)/2)
      (by intros; omega) (by omega) (by omega) x y

/-- Move each target toward the corresponding target in a second plan
by at most k units, preserving feasibility at every integer time k. -/
theorem scheduleWalk (hi lo xs ys : List Nat) (k : Nat)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys) :
    Schedule hi lo (List.zipWith (fun a b => max (a-k) (min (a+k) b)) xs ys) := by
  exact scheduleCombine hi lo xs ys (fun a b => max (a-k) (min (a+k) b))
    (by intros; omega) (by omega) (by omega) x y

/-- A walk of k steps followed by l steps toward the same schedule
agrees with a single walk of k+l steps, even for unequal lengths. -/
theorem walkAdd (xs ys : List Nat) (k l : Nat) :
    let walk := fun n => List.zipWith (fun a b : Nat => max (a-n) (min (a+n) b))
    walk l (walk k xs ys) ys = walk (k+l) xs ys := by
  dsimp only
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith, List.cons.injEq]
      exact ⟨by omega,ih ys⟩

/-- The first arrival time is the largest coordinate discrepancy. -/
theorem walkArrival (xs ys : List Nat) (k : Nat) (len : xs.length = ys.length) :
    List.zipWith (fun a b => max (a-k) (min (a+k) b)) xs ys = ys ↔
      ∀ p ∈ xs.zip ys, p.1 ≤ p.2+k ∧ p.2 ≤ p.1+k := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zipWith, List.cons.injEq, List.zip_cons_cons,
        List.forall_mem_cons, ih ys len]
      exact and_congr (by omega) Iff.rfl

/-- Before arrival at least one coordinate moves at the next step. -/
theorem walkStationary (xs ys : List Nat) (k : Nat) (len : xs.length = ys.length) :
    let walk := fun n => List.zipWith (fun a b : Nat => max (a-n) (min (a+n) b)) xs ys
    walk k = walk (k+1) ↔ walk k = ys := by
  dsimp only
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zipWith, List.cons.injEq, ih ys len]
      exact and_congr (by omega) Iff.rfl

/-- Maximum remaining coordinate displacement on the common prefix. -/
def walkDistance : List Nat → List Nat → Nat
  | x::xs, y::ys => max (max (x-y) (y-x)) (walkDistance xs ys)
  | _, _ => 0

/-- Every step removes exactly one unit of remaining distance until arrival. -/
theorem walkResidual (xs ys : List Nat) (k : Nat) :
    walkDistance (List.zipWith (fun a b => max (a-k) (min (a+k) b)) xs ys) ys =
      walkDistance xs ys - k := by
  induction xs generalizing ys with
  | nil => simp [walkDistance]
  | cons x xs ih =>
    cases ys with
    | nil => simp [walkDistance]
    | cons y ys =>
      simp only [List.zipWith, walkDistance, ih ys]
      omega

/-- The canonical walk travels exactly the elapsed distance up to arrival. -/
theorem walkTravel (xs ys : List Nat) (k : Nat) :
    walkDistance xs (List.zipWith (fun a b => max (a-k) (min (a+k) b)) xs ys) =
      min k (walkDistance xs ys) := by
  induction xs generalizing ys with
  | nil => simp [walkDistance]
  | cons x xs ih =>
    cases ys with
    | nil => simp [walkDistance]
    | cons y ys =>
      simp only [List.zipWith,walkDistance,ih ys]
      omega

/-- No route through an intermediate schedule can beat the direct
maximum displacement, provided the intermediate list omits no targets. -/
theorem walkTriangle (xs ys zs : List Nat) (len : xs.length ≤ ys.length) :
    walkDistance xs zs ≤ walkDistance xs ys + walkDistance ys zs := by
  induction xs generalizing ys zs with
  | nil => simp [walkDistance]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      cases zs with
      | nil => simp [walkDistance]
      | cons z zs =>
        have h := ih ys zs (by simpa using len)
        simp only [walkDistance]
        omega

/-- Two displacement budgets admit a feasible intermediate schedule
exactly when their sum covers the direct distance. -/
theorem scheduleBudgets (hi lo xs ys : List Nat) (k l : Nat)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys) (len : xs.length = ys.length) :
    (∃ zs, Schedule hi lo zs ∧ xs.length = zs.length ∧
      walkDistance xs zs ≤ k ∧ walkDistance zs ys ≤ l) ↔
      walkDistance xs ys ≤ k+l := by
  constructor
  · rintro ⟨zs,_,e,a,b⟩
    have h := walkTriangle xs zs ys (Nat.le_of_eq e)
    omega
  · intro h
    refine ⟨_,scheduleWalk hi lo xs ys k x y,by simp [len],?_,?_⟩
    · rw [walkTravel]
      omega
    · rw [walkResidual]
      omega

/-- Each stage consumes one displacement allowance and must end at
a feasible schedule of the original length. -/
def budgetRoute (hi lo ys : List Nat) : List Nat → List Nat → Prop
  | [], xs => xs = ys
  | k::ks, xs => ∃ zs, Schedule hi lo zs ∧ xs.length = zs.length ∧
      walkDistance xs zs ≤ k ∧ budgetRoute hi lo ys ks zs

theorem routeExact (hi lo xs ys ks : List Nat)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys) (len : xs.length = ys.length) :
    budgetRoute hi lo ys ks xs ↔ walkDistance xs ys ≤ ks.sum := by
  have zero : ∀ us vs : List Nat, us.length = vs.length →
      (us = vs ↔ walkDistance us vs ≤ 0) := by
    intro us
    induction us with
    | nil => intro vs; cases vs <;> simp [walkDistance]
    | cons u us ih =>
      intro vs
      cases vs with
      | nil => simp
      | cons v vs =>
        intro e
        have l := ih vs (by simpa using e)
        simp only [List.cons.injEq,walkDistance]
        rw [l]
        constructor
        · rintro ⟨rfl,h⟩; omega
        · intro h; exact ⟨by omega,by omega⟩
  induction ks generalizing xs with
  | nil => exact zero xs ys len
  | cons k ks ih =>
    rw [budgetRoute,List.sum_cons,← scheduleBudgets hi lo xs ys k ks.sum x y len]
    constructor
    · rintro ⟨zs,z,e,d,r⟩
      exact ⟨zs,z,e,d,(ih zs z (e.symm.trans len)).mp r⟩
    · rintro ⟨zs,z,e,d,r⟩
      exact ⟨zs,z,e,d,(ih zs z (e.symm.trans len)).mpr r⟩

/-- A route split at any stage can use a feasible intermediate schedule
of the original length, even when one stage list is empty. -/
theorem routeSplit (hi lo xs ys ks ls : List Nat)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys) (len : xs.length = ys.length) :
    budgetRoute hi lo ys (ks ++ ls) xs ↔
      ∃ zs, Schedule hi lo zs ∧ xs.length = zs.length ∧
        budgetRoute hi lo zs ks xs ∧ budgetRoute hi lo ys ls zs := by
  rw [routeExact hi lo xs ys _ x y len,List.sum_append,
    ← scheduleBudgets hi lo xs ys ks.sum ls.sum x y len]
  constructor
  · rintro ⟨zs,z,e,a,b⟩
    exact ⟨zs,z,e,(routeExact _ _ _ _ _ x z e).mpr a,
      (routeExact _ _ _ _ _ z y (e.symm.trans len)).mpr b⟩
  · rintro ⟨zs,z,e,a,b⟩
    exact ⟨zs,z,e,(routeExact _ _ _ _ _ x z e).mp a,
      (routeExact _ _ _ _ _ z y (e.symm.trans len)).mp b⟩

/-- On a tight route every intermediate schedule exhausts both budgets. -/
theorem tightRoute (hi lo xs ys zs ks ls : List Nat)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys) (z : Schedule hi lo zs)
    (e : xs.length = zs.length) (f : zs.length = ys.length)
    (tight : walkDistance xs ys = ks.sum + ls.sum)
    (a : budgetRoute hi lo zs ks xs) (b : budgetRoute hi lo ys ls zs) :
    walkDistance xs zs = ks.sum ∧ walkDistance zs ys = ls.sum := by
  have l := (routeExact hi lo xs zs ks x z e).mp a
  have r := (routeExact hi lo zs ys ls z y f).mp b
  have h := walkTriangle xs zs ys (Nat.le_of_eq e)
  omega

/-- Every coordinate realizing the full budget gap is forced at the
intermediate stage, even when other coordinates have slack. -/
theorem forcedCoordinate (xs ys zs : List Nat) (k l i : Nat)
    (a : walkDistance xs zs ≤ k) (b : walkDistance zs ys ≤ l)
    (ix : i < xs.length) (iy : i < ys.length) (iz : i < zs.length)
    (gap : xs[i] + k + l = ys[i]) : zs[i] = xs[i] + k := by
  induction i generalizing xs ys zs with
  | zero =>
    cases xs with
    | nil => simp at ix
    | cons x xs =>
      cases ys with
      | nil => simp at iy
      | cons y ys =>
        cases zs with
        | nil => simp at iz
        | cons z zs =>
          simp only [walkDistance] at a b
          change x + k + l = y at gap
          change z = x + k
          omega
  | succ i ih =>
    cases xs with
    | nil => simp at ix
    | cons x xs =>
      cases ys with
      | nil => simp at iy
      | cons y ys =>
        cases zs with
        | nil => simp at iz
        | cons z zs =>
          simp only [walkDistance] at a b
          exact ih xs ys zs (by omega) (by omega) (by simpa using ix)
            (by simpa using iy) (by simpa using iz) gap

theorem walkSymm (xs ys : List Nat) : walkDistance xs ys = walkDistance ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [walkDistance,ih ys]
      omega

/-- A coordinate spanning the whole budget in either direction
determines the intermediate value uniquely. -/
theorem tightAgreement (xs ys zs ws : List Nat) (k l i : Nat)
    (a : walkDistance xs zs ≤ k) (b : walkDistance zs ys ≤ l)
    (c : walkDistance xs ws ≤ k) (d : walkDistance ws ys ≤ l)
    (ix : i < xs.length) (iy : i < ys.length)
    (iz : i < zs.length) (iw : i < ws.length)
    (gap : xs[i] + k + l = ys[i] ∨ ys[i] + l + k = xs[i]) :
    zs[i] = ws[i] := by
  rcases gap with h | h
  · exact (forcedCoordinate xs ys zs k l i a b ix iy iz h).trans
      (forcedCoordinate xs ys ws k l i c d ix iy iw h).symm
  · rw [walkSymm] at a b c d
    exact (forcedCoordinate ys xs zs l k i b a iy ix iz h).trans
      (forcedCoordinate ys xs ws l k i d c iy ix iw h).symm

/-- If each target spans the full budget, the intermediate list is unique. -/
theorem tightUnique (xs ys zs ws : List Nat) (k l : Nat)
    (a : walkDistance xs zs ≤ k) (b : walkDistance zs ys ≤ l)
    (c : walkDistance xs ws ≤ k) (d : walkDistance ws ys ≤ l)
    (ex : xs.length = zs.length) (ey : ys.length = zs.length)
    (ew : zs.length = ws.length)
    (gap : ∀ i (ix : i < xs.length) (iy : i < ys.length),
      xs[i] + k + l = ys[i] ∨ ys[i] + l + k = xs[i]) : zs = ws := by
  apply List.ext_getElem ew
  intro i iz iw
  have ix : i < xs.length := by omega
  have iy : i < ys.length := by omega
  exact tightAgreement xs ys zs ws k l i a b c d ix iy iz iw (gap i ix iy)

/-- Tight endpoint displacements force the same checkpoint even for
routes with different stage counts and equal cumulative allowances. -/
theorem routeCheckpoint (hi lo xs ys zs ws ks ls ms ns : List Nat)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys)
    (z : Schedule hi lo zs) (w : Schedule hi lo ws)
    (ex : xs.length = zs.length) (ey : ys.length = zs.length)
    (ew : zs.length = ws.length)
    (a : budgetRoute hi lo zs ks xs) (b : budgetRoute hi lo ys ls zs)
    (c : budgetRoute hi lo ws ms xs) (d : budgetRoute hi lo ys ns ws)
    (km : ks.sum = ms.sum) (ln : ls.sum = ns.sum)
    (gap : ∀ i (ix : i < xs.length) (iy : i < ys.length),
      xs[i] + ks.sum + ls.sum = ys[i] ∨ ys[i] + ls.sum + ks.sum = xs[i]) :
    zs = ws := by
  have u := (routeExact _ _ _ _ _ x w (ex.trans ew)).mp c
  have v := (routeExact _ _ _ _ _ w y (ey.trans ew).symm).mp d
  rw [← km] at u
  rw [← ln] at v
  exact tightUnique xs ys zs ws ks.sum ls.sum
    ((routeExact _ _ _ _ _ x z ex).mp a)
    ((routeExact _ _ _ _ _ z y ey.symm).mp b) u v ex ey ew gap

/-- On a tight route the displacement between two checkpoints equals
the sum of the intervening budgets. -/
theorem tightSegment (hi lo xs ys zs ws ks ms ls : List Nat)
    (x : Schedule hi lo xs) (y : Schedule hi lo ys)
    (z : Schedule hi lo zs) (w : Schedule hi lo ws)
    (e : xs.length = zs.length) (f : zs.length = ws.length) (g : ws.length = ys.length)
    (a : budgetRoute hi lo zs ks xs) (b : budgetRoute hi lo ws ms zs)
    (c : budgetRoute hi lo ys ls ws)
    (tight : walkDistance xs ys = ks.sum + ms.sum + ls.sum) :
    walkDistance zs ws = ms.sum := by
  have l := (routeExact _ _ _ _ _ x z e).mp a
  have m := (routeExact _ _ _ _ _ z w f).mp b
  have r := (routeExact _ _ _ _ _ w y g).mp c
  have p := walkTriangle xs zs ys (Nat.le_of_eq e)
  have q := walkTriangle zs ws ys (Nat.le_of_eq f)
  omega

/-- If the endpoints are short of saturation by at most s, then the
middle segment also loses at most s units of its allowance. -/
theorem segmentSlack (xs ys zs ws : List Nat) (k m l s : Nat)
    (e : xs.length = zs.length) (f : zs.length = ws.length)
    (a : walkDistance xs zs ≤ k) (b : walkDistance zs ws ≤ m)
    (c : walkDistance ws ys ≤ l)
    (near : k + m + l ≤ walkDistance xs ys + s) :
    m - s ≤ walkDistance zs ws ∧ walkDistance zs ws ≤ m := by
  have p := walkTriangle xs zs ys (Nat.le_of_eq e)
  have q := walkTriangle zs ws ys (Nat.le_of_eq f)
  omega

theorem totalSegmentSlack (xs ys zs ws : List Nat) (k m l s : Nat)
    (e : xs.length = zs.length) (f : zs.length = ws.length)
    (a : walkDistance xs zs ≤ k) (b : walkDistance zs ws ≤ m)
    (c : walkDistance ws ys ≤ l)
    (near : k + m + l ≤ walkDistance xs ys + s) :
    (k - walkDistance xs zs) + (m - walkDistance zs ws) +
      (l - walkDistance ws ys) ≤ s := by
  have p := walkTriangle xs zs ys (Nat.le_of_eq e)
  have q := walkTriangle zs ws ys (Nat.le_of_eq f)
  omega

theorem routeDeficit (xs ys zs ws : List Nat) (k m l : Nat)
    (e : xs.length = zs.length) (f : zs.length = ws.length)
    (a : walkDistance xs zs ≤ k) (b : walkDistance zs ws ≤ m)
    (c : walkDistance ws ys ≤ l)
    : k + m + l - walkDistance xs ys =
      (k - walkDistance xs zs) + (m - walkDistance zs ws) +
      (l - walkDistance ws ys) +
      (walkDistance xs zs + walkDistance zs ys - walkDistance xs ys) +
      (walkDistance zs ws + walkDistance ws ys - walkDistance zs ys) := by
  have p := walkTriangle xs zs ys (Nat.le_of_eq e)
  have q := walkTriangle zs ws ys (Nat.le_of_eq f)
  omega

/-- A tight route forces every intermediate coordinate attaining
the endpoint distance to move at full speed in the same direction. -/
theorem tightHead (x y z k l : Nat) (xs ys zs : List Nat)
    (a : walkDistance (x::xs) (z::zs) ≤ k)
    (b : walkDistance (z::zs) (y::ys) ≤ l)
    (tight : max (x-y) (y-x) = k+l) :
    (z = x+k ∧ y = z+l) ∨ (x = z+k ∧ z = y+l) := by
  simp only [walkDistance] at a b
  omega

theorem tightCoordinate (xs ys zs : List Nat) (k l i x y z : Nat)
    (a : walkDistance xs zs ≤ k) (b : walkDistance zs ys ≤ l)
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) (hz : zs[i]? = some z)
    (tight : max (x-y) (y-x) = k+l) :
    (z = x+k ∧ y = z+l) ∨ (x = z+k ∧ z = y+l) := by
  induction i generalizing xs ys zs with
  | zero =>
    cases xs <;> cases ys <;> cases zs <;> simp at hx hy hz
    subst_vars
    exact tightHead _ _ _ _ _ _ _ _ a b tight
  | succ i ih =>
    cases xs <;> cases ys <;> cases zs <;> simp at hx hy hz
    simp only [walkDistance] at a b
    exact ih _ _ _ (by omega) (by omega) hx hy hz

/-- A positive distance has a concrete coordinate witness, even
when the two schedules have different lengths. -/
theorem positiveWalkWitness (xs ys : List Nat) (pos : 0 < walkDistance xs ys) :
    ∃ i x y : Nat, xs[i]? = some x ∧ ys[i]? = some y ∧
      max (x-y) (y-x) = walkDistance xs ys := by
  induction xs generalizing ys with
  | nil => simp [walkDistance] at pos
  | cons x xs ih =>
    cases ys with
    | nil => simp [walkDistance] at pos
    | cons y ys =>
      simp only [walkDistance] at pos ⊢
      by_cases h : walkDistance xs ys ≤ max (x-y) (y-x)
      · exact ⟨0,x,y,rfl,rfl,(Nat.max_eq_left h).symm⟩
      have lt := Nat.lt_of_not_ge h
      obtain ⟨i,u,v,hu,hv,e⟩ := ih ys (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
      exact ⟨i+1,u,v,hu,hv,e.trans (Nat.max_eq_right (Nat.le_of_lt lt)).symm⟩

/-- A single endpoint witness controls all intermediate schedules
whose two budgets sum to the positive endpoint distance. -/
theorem commonTightCoordinate (xs ys : List Nat) (pos : 0 < walkDistance xs ys) :
    ∃ i x y : Nat, xs[i]? = some x ∧ ys[i]? = some y ∧
      ∀ (zs : List Nat) (k l z : Nat), k+l = walkDistance xs ys →
      walkDistance xs zs ≤ k → walkDistance zs ys ≤ l → zs[i]? = some z →
      (z = x+k ∧ y = z+l) ∨ (x = z+k ∧ z = y+l) := by
  obtain ⟨i,x,y,hx,hy,e⟩ := positiveWalkWitness xs ys pos
  refine ⟨i,x,y,hx,hy,?_⟩
  intro zs k l z budget a b hz
  exact tightCoordinate xs ys zs k l i x y z a b hx hy hz (e.trans budget.symm)

theorem orientedTightCoordinate (xs ys : List Nat) (pos : 0 < walkDistance xs ys) :
    ∃ i x y : Nat, xs[i]? = some x ∧ ys[i]? = some y ∧
      ∀ (zs : List Nat) (k l z : Nat), k+l = walkDistance xs ys →
      walkDistance xs zs ≤ k → walkDistance zs ys ≤ l → zs[i]? = some z →
      (x < y → z = x+k ∧ y = z+l) ∧ (y < x → x = z+k ∧ z = y+l) ∧ x ≠ y := by
  obtain ⟨i,x,y,hx,hy,e⟩ := positiveWalkWitness xs ys pos
  refine ⟨i,x,y,hx,hy,?_⟩
  intro zs k l z budget a b hz
  have h := tightCoordinate xs ys zs k l i x y z a b hx hy hz (e.trans budget.symm)
  omega

/-- Two tight intermediate stages are separated by at least the
difference of their elapsed budgets, even on different routes. -/
theorem tightSeparation (xs ys zs ws : List Nat) (k l : Nat)
    (e : xs.length ≤ zs.length) (f : zs.length ≤ ws.length)
    (a : walkDistance xs zs ≤ k)
    (b : walkDistance ws ys + l ≤ walkDistance xs ys) :
    l - k ≤ walkDistance zs ws := by
  have p := walkTriangle xs zs ys e
  have q := walkTriangle zs ws ys f
  omega

/-- Elapsed budget is a Lipschitz function on the union of all
tight routes between fixed endpoints. -/
theorem tightTimeDistance (xs ys zs ws : List Nat) (k l : Nat)
    (e : xs.length = zs.length) (f : zs.length = ws.length)
    (a : walkDistance xs zs ≤ k) (b : walkDistance xs ws ≤ l)
    (c : walkDistance zs ys + k ≤ walkDistance xs ys)
    (d : walkDistance ws ys + l ≤ walkDistance xs ys) :
    max (k-l) (l-k) ≤ walkDistance zs ws := by
  have p := tightSeparation xs ys zs ws k l (Nat.le_of_eq e) (Nat.le_of_eq f) a d
  have q := tightSeparation xs ys ws zs l k (Nat.le_of_eq (e.trans f)) (Nat.le_of_eq f.symm) b c
  rw [walkSymm ws zs] at q
  omega

theorem tightSpliceExact (xs ys zs ws : List Nat) (k l : Nat) (order : k ≤ l)
    (e : xs.length = zs.length) (f : zs.length = ws.length)
    (a : walkDistance xs zs ≤ k) (b : walkDistance xs ws ≤ l)
    (c : walkDistance zs ys + k ≤ walkDistance xs ys)
    (d : walkDistance ws ys + l ≤ walkDistance xs ys) :
    walkDistance xs zs + walkDistance zs ws + walkDistance ws ys =
      walkDistance xs ys ↔ walkDistance zs ws = l-k := by
  have p := walkTriangle xs zs ys (Nat.le_of_eq e)
  have q := walkTriangle xs ws ys (Nat.le_of_eq (e.trans f))
  omega

/-- Compatible successive joins force the outer join to be tight. -/
theorem tightJoinTrans (xs ys zs ws vs : List Nat) (k l m : Nat)
    (e : xs.length ≤ zs.length) (f : zs.length ≤ ws.length)
    (g : zs.length ≤ vs.length) (kl : k ≤ l) (lm : l ≤ m)
    (a : walkDistance xs zs ≤ k) (b : walkDistance vs ys + m ≤ walkDistance xs ys)
    (zw : walkDistance zs ws ≤ l-k) (wv : walkDistance ws vs ≤ m-l) :
    walkDistance zs vs = m-k := by
  have lower := tightSeparation xs ys zs vs k m e g a b
  have upper := walkTriangle zs ws vs f
  omega

/-- A chain of compatible stages cannot lose time on any shortcut. -/
theorem chainShortcut (xs ys : List Nat) (n : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys) :
    walkDistance (z 0) (z n) + time 0 = time n := by
  have upper : ∀ i, i ≤ n → walkDistance (z 0) (z i) + time 0 ≤ time i := by
    intro i
    induction i with
    | zero =>
      intro _
      have zero : ∀ as' : List Nat, walkDistance as' as' = 0 := by
        intro as'
        induction as' with
        | nil => rfl
        | cons x tail ih => simp [walkDistance,ih]
      simp [zero]
    | succ i ih =>
      intro h
      have p := ih (by omega)
      have q := step i h
      have t := walkTriangle (z 0) (z i) (z (i+1))
        (Nat.le_of_eq ((len 0).trans (len i).symm))
      omega
  have u := upper n (Nat.le_refl n)
  have v := tightSeparation xs ys (z 0) (z n) (time 0) (time n)
    (Nat.le_of_eq (len 0).symm) (Nat.le_of_eq ((len 0).trans (len n).symm)) start finish
  omega

theorem chainSlack (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ i j, i ≤ j → j ≤ n → walkDistance (z i) (z j) + time i ≤ time j ∧
      time j ≤ walkDistance (z i) (z j) + time i + slack := by
  have upper : ∀ j, j ≤ n → ∀ i, i ≤ j →
      walkDistance (z i) (z j) + time i ≤ time j := by
    have zero : ∀ v : List Nat, walkDistance v v = 0 := by
      intro v
      induction v with
      | nil => rfl
      | cons x xs ih => simp [walkDistance,ih]
    intro j
    induction j with
    | zero =>
      intro _ i hi
      have h : i = 0 := by omega
      simp [h,zero]
    | succ j ih =>
      intro h i hi
      by_cases same : i = j+1
      · simp [same,zero]
      have p := ih (by omega) i (by omega)
      have q := step j h
      have t := walkTriangle (z i) (z j) (z (j+1)) (Nat.le_of_eq ((len i).trans (len j).symm))
      omega
  intro i j ij jn
  have a := upper i (Nat.le_trans ij jn) 0 (Nat.zero_le i)
  have b := upper j jn i ij
  have c := upper n (Nat.le_refl n) j jn
  have p := walkTriangle (z 0) (z i) (z n) (Nat.le_of_eq ((len 0).trans (len i).symm))
  have q := walkTriangle (z i) (z j) (z n) (Nat.le_of_eq ((len i).trans (len j).symm))
  have r := walkTriangle xs (z 0) ys (Nat.le_of_eq (len 0).symm)
  have t := walkTriangle (z 0) (z n) ys (Nat.le_of_eq ((len 0).trans (len n).symm))
  omega

theorem chainIsometry (xs ys : List Nat) (n : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys) :
    ∀ i j, i ≤ j → j ≤ n → walkDistance (z i) (z j) + time i = time j := by
  intro i j ij jn
  have h := chainSlack xs ys n 0 z time len step start finish i j ij jn
  omega

theorem chainClock (xs ys : List Nat) (n : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys)
    (pos : time 0 < time n) :
    ∃ k x y : Nat, (z 0)[k]? = some x ∧ (z n)[k]? = some y ∧
      ∀ i, i ≤ n → ∃ v, (z i)[k]? = some v ∧
        ((x < y ∧ v + time 0 = x + time i) ∨ (y < x ∧ v + time i = x + time 0)) := by
  have iso := chainIsometry xs ys n z time len step start finish
  have total := iso 0 n (Nat.zero_le n) (Nat.le_refl n)
  obtain ⟨k,x,y,hx,hy,e⟩ := positiveWalkWitness (z 0) (z n) (by omega)
  refine ⟨k,x,y,hx,hy,?_⟩
  intro i hi
  obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp hx
  have hv : k < (z i).length := by rw [len]; rw [len] at hk; exact hk
  have a := iso 0 i (Nat.zero_le i) hi
  have b := iso i n hi (Nat.le_refl n)
  have h : (z i)[k]? = some ((z i)[k]) := List.getElem?_eq_some_iff.mpr ⟨hv,rfl⟩
  refine ⟨_,h,?_⟩
  have t := tightCoordinate (z 0) (z n) (z i) (time i-time 0) (time n-time i)
    k x y _ (by omega) (by omega) hx hy h (by omega)
  omega

theorem chainProjection (xs ys : List Nat) (n : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys)
    (pos : time 0 < time n) :
    ∃ k : Nat, ∀ i j, i ≤ j → j ≤ n → ∃ a b,
      (z i)[k]? = some a ∧ (z j)[k]? = some b ∧
      max (a-b) (b-a) = walkDistance (z i) (z j) := by
  obtain ⟨k,x,y,_,_,clock⟩ := chainClock xs ys n z time len step start finish pos
  refine ⟨k,?_⟩
  intro i j ij jn
  obtain ⟨a,ha,p⟩ := clock i (Nat.le_trans ij jn)
  obtain ⟨b,hb,q⟩ := clock j jn
  have h := chainIsometry xs ys n z time len step start finish i j ij jn
  exact ⟨a,b,ha,hb,by omega⟩

theorem disjointSlack (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → l ≤ n →
      (time j - time i - walkDistance (z i) (z j)) +
      (time l - time k - walkDistance (z k) (z l)) ≤ slack := by
  intro i j k l ij jk kl ln
  have h := chainSlack xs ys n slack z time len step start finish
  have a := h i j ij (by omega)
  have b := h j k jk (by omega)
  have c := h k l kl ln
  have d := h i l (by omega) ln
  have p := walkTriangle (z i) (z j) (z l) (Nat.le_of_eq ((len i).trans (len j).symm))
  have q := walkTriangle (z j) (z k) (z l) (Nat.le_of_eq ((len j).trans (len k).symm))
  omega

/-- An ordered collection of disjoint intervals shares one
slack budget, regardless of the number of intervals. -/
theorem intervalSlack (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      (intervals.map (fun p => time p.2 - time p.1 -
        walkDistance (z p.1) (z p.2))).sum ≤ slack := by
  have h := chainSlack xs ys n slack z time len step start finish
  have aux : ∀ ps : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ ps, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      ps.Pairwise (fun p q => p.2 ≤ q.1) →
      (ps.map (fun p => time p.2 - time p.1 -
        walkDistance (z p.1) (z p.2))).sum + time lo + walkDistance (z lo) (z n) ≤ time n := by
    intro ps
    induction ps with
    | nil =>
      intro lo hl _ _
      simp only [List.map_nil,List.sum_nil]
      have t := (h lo n hl (Nat.le_refl n)).1
      omega
    | cons p ps ih =>
      intro lo hl bounds sorted
      obtain ⟨a,b,c⟩ := bounds p (by simp)
      obtain ⟨r,t⟩ := List.pairwise_cons.mp sorted
      have u := ih p.2 c (fun q hq =>
        ⟨r q hq,(bounds q (List.mem_cons_of_mem _ hq)).2⟩) t
      have v := (h lo p.1 a (Nat.le_trans b c)).1
      have w := (h p.1 p.2 b c).1
      have x := walkTriangle (z lo) (z p.1) (z n) (Nat.le_of_eq ((len lo).trans (len p.1).symm))
      have y := walkTriangle (z p.1) (z p.2) (z n) (Nat.le_of_eq ((len p.1).trans (len p.2).symm))
      simp only [List.map_cons,List.sum_cons]
      omega
  intro ps lo hl bounds sorted
  have u := aux ps lo hl bounds sorted
  have v := (h lo n hl (Nat.le_refl n)).2
  omega

theorem countLossyIntervals (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ loss : Nat, (∀ p ∈ intervals,
        walkDistance (z p.1) (z p.2) + time p.1 + loss ≤ time p.2) →
      intervals.length * loss ≤ slack := by
  intro intervals lo hl bounds sorted loss loses
  apply Nat.le_trans _ (intervalSlack xs ys n slack z time len step start finish
    intervals lo hl bounds sorted)
  clear sorted bounds
  induction intervals with
  | nil => simp
  | cons p ps ih =>
    have a := loses p (by simp)
    have b := ih (fun q h => loses q (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

theorem uniformIntervalExists (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ loss, slack < intervals.length * loss →
      ∃ p ∈ intervals, ∀ i j, p.1 ≤ i → i ≤ j → j ≤ p.2 →
        time j < walkDistance (z i) (z j) + time i + loss := by
  intro intervals lo hl bounds sorted loss many
  apply Classical.byContradiction
  intro none
  apply Nat.not_le.mpr many
  apply countLossyIntervals xs ys n slack z time len step start finish intervals lo hl bounds sorted loss
  intro p hp
  apply Nat.le_of_not_gt
  intro small
  refine none ⟨p,hp,?_⟩
  intro i j pi ij jp
  have pn := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have left := (chain p.1 i pi (by omega)).1
  have right := (chain j p.2 jp pn).1
  have a := walkTriangle (z p.1) (z i) (z p.2) (by simp only [len,Nat.le_refl])
  have b := walkTriangle (z i) (z j) (z p.2) (by simp only [len,Nat.le_refl])
  omega

theorem tightIntervalExists (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      ∃ p ∈ intervals, walkDistance (z p.1) (z p.2) + time p.1 = time p.2 := by
  intro intervals lo hl bounds sorted many
  obtain ⟨p,hp,uniform⟩ := uniformIntervalExists xs ys n slack z time len step start finish
    intervals lo hl bounds sorted 1 (by simpa using many)
  obtain ⟨_,ij,jn⟩ := bounds p hp
  have small := uniform p.1 p.2 (Nat.le_refl _) ij (Nat.le_refl _)
  have lower := (chainSlack xs ys n slack z time len step start finish p.1 p.2 ij jn).1
  exact ⟨p,hp,by omega⟩

theorem lossFrequency (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ loss : Nat, (intervals.filter (fun p =>
        decide (walkDistance (z p.1) (z p.2) + time p.1 + loss ≤ time p.2))).length * loss ≤ slack := by
  intro intervals lo hl bounds sorted loss
  apply countLossyIntervals xs ys n slack z time len step start finish _ lo hl
  · intro p hp
    exact bounds p (List.mem_filter.mp hp).1
  · exact sorted.sublist (List.filter_sublist)
  · intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem variableLossBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ cost : Nat × Nat → Nat, (∀ p ∈ intervals,
        walkDistance (z p.1) (z p.2) + time p.1 + cost p ≤ time p.2) →
      (intervals.map cost).sum ≤ slack := by
  intro intervals lo hl bounds sorted cost valid
  apply Nat.le_trans _ (intervalSlack xs ys n slack z time len step start finish
    intervals lo hl bounds sorted)
  clear bounds sorted
  induction intervals with
  | nil => simp
  | cons p ps ih =>
    have head := valid p (by simp)
    have tail := ih (fun q h => valid q (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem nestedLossBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ l r : Nat × Nat → Nat, (∀ p ∈ intervals, p.1 ≤ l p ∧ l p ≤ r p ∧ r p ≤ p.2) →
      (intervals.map (fun p => time (r p) - time (l p) -
        walkDistance (z (l p)) (z (r p)))).sum ≤ slack := by
  intro intervals lo hl bounds sorted l r nested
  apply variableLossBudget xs ys n slack z time len step start finish intervals lo hl bounds sorted
  intro p hp
  obtain ⟨pl,lr,rp⟩ := nested p hp
  have pn := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have left := (chain p.1 (l p) pl (by omega)).1
  have mid := (chain (l p) (r p) lr (by omega)).1
  have right := (chain (r p) p.2 rp pn).1
  have a := walkTriangle (z p.1) (z (l p)) (z p.2) (by simp only [len,Nat.le_refl])
  have b := walkTriangle (z (l p)) (z (r p)) (z p.2) (by simp only [len,Nat.le_refl])
  omega

theorem detourBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ mid : Nat × Nat → Nat, (∀ p ∈ intervals, p.1 ≤ mid p ∧ mid p ≤ p.2) →
      (intervals.map (fun p => walkDistance (z p.1) (z (mid p)) +
        walkDistance (z (mid p)) (z p.2) - walkDistance (z p.1) (z p.2))).sum ≤ slack := by
  intro intervals lo hl bounds sorted mid inside
  apply variableLossBudget xs ys n slack z time len step start finish intervals lo hl bounds sorted
  intro p hp
  obtain ⟨a,b⟩ := inside p hp
  have pn := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have left := (chain p.1 (mid p) a (by omega)).1
  have right := (chain (mid p) p.2 b pn).1
  have tri := walkTriangle (z p.1) (z (mid p)) (z p.2) (by simp only [len,Nat.le_refl])
  omega

theorem returnBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ mid : Nat × Nat → Nat, (∀ p ∈ intervals, p.1 ≤ mid p ∧ mid p ≤ p.2) →
      (∀ p ∈ intervals, z p.1 = z p.2) →
      2 * (intervals.map (fun p => walkDistance (z p.1) (z (mid p)))).sum ≤ slack := by
  intro intervals lo hl bounds sorted mid inside returns
  apply Nat.le_trans _ (detourBudget xs ys n slack z time len step start finish
    intervals lo hl bounds sorted mid inside)
  clear bounds sorted inside
  have zero : ∀ v : List Nat, walkDistance v v = 0 := by
    intro v
    induction v with
    | nil => rfl
    | cons x xs ih => simp [walkDistance,ih]
  induction intervals with
  | nil => simp
  | cons p ps ih =>
    have tail := ih (fun q h => returns q (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons]
    rw [← returns p (by simp),zero,walkSymm (z (mid p)) (z p.1)]
    omega

theorem excursionBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ mid : Nat × Nat → Nat, (∀ p ∈ intervals, p.1 ≤ mid p ∧ mid p ≤ p.2) →
      2 * (intervals.map (fun p => walkDistance (z p.1) (z (mid p)) -
        walkDistance (z p.1) (z p.2))).sum ≤ slack := by
  intro intervals lo hl bounds sorted mid inside
  apply Nat.le_trans _ (detourBudget xs ys n slack z time len step start finish
    intervals lo hl bounds sorted mid inside)
  clear bounds sorted inside
  induction intervals with
  | nil => simp
  | cons p ps ih =>
    have tri := walkTriangle (z p.1) (z p.2) (z (mid p)) (by simp only [len,Nat.le_refl])
    rw [walkSymm (z p.2) (z (mid p))] at tri
    simp only [List.map_cons,List.sum_cons]
    omega

theorem excursionFrequency (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ mid : Nat × Nat → Nat, (∀ p ∈ intervals, p.1 ≤ mid p ∧ mid p ≤ p.2) →
      ∀ radius : Nat, (∀ p ∈ intervals, walkDistance (z p.1) (z p.2) + radius ≤
        walkDistance (z p.1) (z (mid p))) →
      intervals.length * (2 * radius) ≤ slack := by
  intro intervals lo hl bounds sorted mid inside radius far
  apply Nat.le_trans _ (excursionBudget xs ys n slack z time len step start finish
    intervals lo hl bounds sorted mid inside)
  clear bounds sorted inside
  induction intervals with
  | nil => simp
  | cons p ps ih =>
    have head := far p (by simp)
    have tail := ih (fun q h => far q (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

theorem uniformExcursionBound (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ radius, slack < intervals.length * (2 * radius) →
      ∃ p ∈ intervals, ∀ i k j, p.1 ≤ i → i ≤ k → k ≤ j → j ≤ p.2 →
        walkDistance (z i) (z k) < walkDistance (z i) (z j) + radius := by
  intro intervals lo hl bounds sorted radius many
  obtain ⟨p,hp,small⟩ := uniformIntervalExists xs ys n slack z time len step start finish
    intervals lo hl bounds sorted (2 * radius) many
  refine ⟨p,hp,?_⟩
  intro i k j pi ik kj jp
  have pn := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have left := (chain i k ik (by omega)).1
  have right := (chain k j kj (by omega)).1
  have upper := small i j pi (by omega) jp
  have tri := walkTriangle (z i) (z j) (z k) (by simp only [len,Nat.le_refl])
  rw [walkSymm (z j) (z k)] at tri
  omega

theorem nestedDiameterBound (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      ∀ radius, slack < intervals.length * (2 * radius) →
      ∃ p ∈ intervals, ∀ i j, p.1 ≤ i → i ≤ j → j ≤ p.2 →
        walkDistance (z i) (z j) < walkDistance (z p.1) (z p.2) + radius := by
  intro intervals lo hl bounds sorted radius many
  obtain ⟨p,hp,small⟩ := uniformIntervalExists xs ys n slack z time len step start finish
    intervals lo hl bounds sorted (2 * radius) many
  refine ⟨p,hp,?_⟩
  intro i j pi ij jp
  obtain ⟨_,order,pn⟩ := bounds p hp
  have chain := chainSlack xs ys n slack z time len step start finish
  have left := (chain p.1 i pi (by omega)).1
  have mid := (chain i j ij (by omega)).1
  have right := (chain j p.2 jp pn).1
  have upper := small p.1 p.2 (Nat.le_refl _) order (Nat.le_refl _)
  have a := walkTriangle (z i) (z p.1) (z j) (by simp only [len,Nat.le_refl])
  have b := walkTriangle (z p.1) (z p.2) (z j) (by simp only [len,Nat.le_refl])
  rw [walkSymm (z i) (z p.1)] at a
  rw [walkSymm (z p.2) (z j)] at b
  omega

theorem geodesicInterval (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      ∃ p ∈ intervals, ∀ i k j, p.1 ≤ i → i ≤ k → k ≤ j → j ≤ p.2 →
        walkDistance (z i) (z k) + walkDistance (z k) (z j) = walkDistance (z i) (z j) := by
  intro intervals lo hl bounds sorted many
  obtain ⟨p,hp,small⟩ := uniformIntervalExists xs ys n slack z time len step start finish
    intervals lo hl bounds sorted 1 (by simpa using many)
  refine ⟨p,hp,?_⟩
  intro i k j pi ik kj jp
  have pn := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have left := (chain i k ik (by omega)).1
  have right := (chain k j kj (by omega)).1
  have upper := small i j pi (by omega) jp
  have tri := walkTriangle (z i) (z k) (z j) (by simp only [len,Nat.le_refl])
  omega

theorem coordinateInterval (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      ∃ p ∈ intervals, ∃ i x y : Nat, (z p.1)[i]? = some x ∧ (z p.2)[i]? = some y ∧
        ∀ k v, p.1 ≤ k → k ≤ p.2 → (z k)[i]? = some v →
          (x < y → v = x + (time k - time p.1)) ∧
          (y < x → x = v + (time k - time p.1)) ∧ x ≠ y := by
  intro intervals lo hl bounds sorted many positive
  obtain ⟨p,hp,small⟩ := uniformIntervalExists xs ys n slack z time len step start finish
    intervals lo hl bounds sorted 1 (by simpa using many)
  obtain ⟨i,x,y,hx,hy,tight⟩ := orientedTightCoordinate _ _ (positive p hp)
  refine ⟨p,hp,i,x,y,hx,hy,?_⟩
  intro k v pk kp hv
  obtain ⟨_,order,pn⟩ := bounds p hp
  have chain := chainSlack xs ys n slack z time len step start finish
  have a := (chain p.1 k pk (by omega)).1
  have b := (chain k p.2 kp pn).1
  have c := (chain p.1 p.2 order pn).1
  have d := small p.1 p.2 (Nat.le_refl _) order (Nat.le_refl _)
  have h := tight (z k) (time k - time p.1) (time p.2 - time k) v
    (by omega) (by omega) (by omega) hv
  exact ⟨fun e => (h.1 e).1,fun e => (h.2.1 e).1,h.2.2⟩

theorem coordinateSpeed (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      ∃ p ∈ intervals, ∃ i : Nat, ∀ k l, p.1 ≤ k → k ≤ l → l ≤ p.2 →
        ∃ u v, (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
          max (u-v) (v-u) = time l - time k := by
  intro intervals lo hl bounds sorted many positive
  obtain ⟨p,hp,i,x,y,hx,_,tight⟩ := coordinateInterval xs ys n slack z time len step
    start finish intervals lo hl bounds sorted many positive
  have idx : i < (z p.1).length := (List.getElem?_eq_some_iff.mp hx).choose
  have valid : ∀ k, i < (z k).length := by
    intro k
    rw [len] at idx ⊢
    exact idx
  refine ⟨p,hp,i,?_⟩
  intro k l pk kl lp
  have a := List.getElem?_eq_getElem (valid k)
  have b := List.getElem?_eq_getElem (valid l)
  refine ⟨_,_,a,b,?_⟩
  have h := tight k _ pk (by omega) a
  have g := tight l _ (by omega) lp b
  have pn := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have first := (chain p.1 k pk (by omega)).1
  have second := (chain k l kl (by omega)).1
  omega

theorem coordinateObstruction (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l u v, p.1 ≤ k ∧ k ≤ l ∧ l ≤ p.2 ∧
        (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
        max (u-v) (v-u) < time l - time k) →
      intervals.length ≤ slack := by
  intro intervals lo hl bounds sorted positive blocked
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨p,hp,i,speed⟩ := coordinateSpeed xs ys n slack z time len step start finish
    intervals lo hl bounds sorted many positive
  obtain ⟨_,order,_⟩ := bounds p hp
  obtain ⟨_,_,h,_,_⟩ := speed p.1 p.1 (Nat.le_refl _) (Nat.le_refl _) order
  have idx := (List.getElem?_eq_some_iff.mp h).choose
  rw [len] at idx
  obtain ⟨k,l,u,v,pk,kl,lp,hk,hl',slow⟩ := blocked p hp i idx
  obtain ⟨x,y,hx,hy,fast⟩ := speed k l pk kl lp
  have ex := Option.some.inj (hk.symm.trans hx)
  have ey := Option.some.inj (hl'.symm.trans hy)
  omega

theorem stalledIntervals (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k v,
        p.1 ≤ k ∧ k < p.2 ∧ time k < time (k+1) ∧
        (z k)[i]? = some v ∧ (z (k+1))[i]? = some v) →
      0 < xs.length → intervals.length ≤ slack := by
  intro intervals lo hl bounds sorted stalled nonempty
  rw [← Nat.mul_one intervals.length]
  apply countLossyIntervals xs ys n slack z time len step start finish intervals lo hl bounds sorted 1
  intro p hp
  obtain ⟨_,order,pn⟩ := bounds p hp
  have chain := chainSlack xs ys n slack z time len step start finish
  have lower := (chain p.1 p.2 order pn).1
  by_cases pos : 0 < walkDistance (z p.1) (z p.2)
  · obtain ⟨i,x,y,hx,_,tight⟩ := orientedTightCoordinate _ _ pos
    have idx := (List.getElem?_eq_some_iff.mp hx).choose
    rw [len] at idx
    obtain ⟨k,v,pk,kp,inc,hv,hw⟩ := stalled p hp i idx
    have a := (chain p.1 k pk (by omega)).1
    have b := (chain (k+1) p.2 kp pn).1
    have c := (chain p.1 (k+1) (by omega) (by omega)).1
    have d := (chain k p.2 (by omega) pn).1
    apply Nat.le_of_not_gt
    intro bad
    have h := tight (z k) (time k-time p.1) (time p.2-time k) v (by omega) (by omega) (by omega) hv
    have g := tight (z (k+1)) (time (k+1)-time p.1) (time p.2-time (k+1)) v
      (by omega) (by omega) (by omega) hw
    omega
  · obtain ⟨k,_,pk,kp,inc,_,_⟩ := stalled p hp 0 nonempty
    have a := (chain p.1 k pk (by omega)).1
    have b := (chain (k+1) p.2 kp pn).1
    omega

private theorem coordinateDistanceBound : ∀ (a b : List Nat) (i x y : Nat), a[i]? = some x → b[i]? = some y →
      max (x-y) (y-x) ≤ walkDistance a b := by
    intro a b i
    induction i generalizing a b with
    | zero =>
      cases a <;> cases b <;> simp [walkDistance] <;> grind
    | succ i ih =>
      cases a <;> cases b <;> simp [walkDistance]
      exact fun x y hx hy => Nat.le_trans (ih _ _ x y hx hy) (by omega)

/-- Each interval pays at least the smallest coordinate deficit.
The slow subinterval may depend on the coordinate. -/
theorem coordinateDeficitBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l u v,
        p.1 ≤ k ∧ k ≤ l ∧ l ≤ p.2 ∧ (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
        max (u-v) (v-u) + time k + cost p ≤ time l) →
      (intervals.map cost).sum ≤ slack := by
  intro intervals lo hl bounds sorted nonempty cost slow
  apply variableLossBudget xs ys n slack z time len step start finish intervals lo hl bounds sorted
  have coord := coordinateDistanceBound
  intro p hp
  have pn := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  by_cases pos : 0 < walkDistance (z p.1) (z p.2)
  · obtain ⟨i,x,y,hx,hy,eq⟩ := positiveWalkWitness _ _ pos
    have idx := (List.getElem?_eq_some_iff.mp hx).choose
    rw [len] at idx
    obtain ⟨k,l,u,v,pk,kl,lp,hu,hv,h⟩ := slow p hp i idx
    have a := (chain p.1 k pk (by omega)).1
    have b := (chain l p.2 lp pn).1
    have c := coord _ _ i _ _ hx hu
    have d := coord _ _ i _ _ hv hy
    omega
  · obtain ⟨k,l,u,v,pk,kl,lp,_,_,h⟩ := slow p hp 0 nonempty
    have a := (chain p.1 k pk (by omega)).1
    have b := (chain l p.2 lp pn).1
    omega

/-- A large total requested deficit forces one coordinate to
track elapsed time on every subinterval of one selected interval. -/
theorem uniformCoordinateDeficit (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      slack < (intervals.map cost).sum →
      ∃ p ∈ intervals, ∃ i : Nat, i < xs.length ∧ ∀ k l, p.1 ≤ k → k ≤ l → l ≤ p.2 →
        ∃ u v, (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
          time l < max (u-v) (v-u) + time k + cost p := by
  intro intervals lo hl bounds sorted nonempty cost large
  apply Classical.byContradiction
  intro none
  apply Nat.not_le.mpr large
  apply coordinateDeficitBudget xs ys n slack z time len step start finish
    intervals lo hl bounds sorted nonempty cost
  intro p hp i hi
  apply Classical.byContradiction
  intro noPair
  refine none ⟨p,hp,i,hi,?_⟩
  intro k l pk kl lp
  have valid : ∀ t, i < (z t).length := fun t => by rw [len]; exact hi
  refine ⟨_,_,List.getElem?_eq_getElem (valid k),List.getElem?_eq_getElem (valid l),?_⟩
  exact Nat.lt_of_not_ge fun bad => noPair ⟨k,l,_,_,pk,kl,lp,
    List.getElem?_eq_getElem (valid k),List.getElem?_eq_getElem (valid l),bad⟩

/-- One interval has a coordinate whose time deficit on every
subinterval is at most the integer average slack. -/
theorem averageCoordinateDeficit (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → 0 < intervals.length →
      ∃ p ∈ intervals, ∃ i : Nat, i < xs.length ∧ ∀ k l, p.1 ≤ k → k ≤ l → l ≤ p.2 →
        ∃ u v, (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
          time l ≤ max (u-v) (v-u) + time k + slack / intervals.length := by
  intro intervals lo hl bounds sorted nonempty pos
  let cost := slack / intervals.length + 1
  have total : ∀ ps : List (Nat × Nat),
      (ps.map (fun _ => cost)).sum = ps.length * cost := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  have many : slack < (intervals.map (fun _ => cost)).sum := by
    rw [total,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  obtain ⟨p,hp,i,hi,h⟩ := uniformCoordinateDeficit xs ys n slack z time len step start finish
    intervals lo hl bounds sorted nonempty (fun _ => cost) many
  refine ⟨p,hp,i,hi,?_⟩
  intro k l pk kl lp
  obtain ⟨u,v,hu,hv,small⟩ := h k l pk kl lp
  exact ⟨u,v,hu,hv,by unfold cost at small; omega⟩

theorem exactCoordinateOfManyIntervals (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → slack < intervals.length →
      ∃ p ∈ intervals, ∃ i : Nat, i < xs.length ∧ ∀ k l, p.1 ≤ k → k ≤ l → l ≤ p.2 →
        ∃ u v, (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
          time l ≤ max (u-v) (v-u) + time k := by
  intro intervals lo hl bounds sorted nonempty many
  have h := averageCoordinateDeficit xs ys n slack z time len step start finish
    intervals lo hl bounds sorted nonempty (Nat.zero_lt_of_lt many)
  simpa only [Nat.div_eq_of_lt many, Nat.add_zero] using h

theorem coordinateTimeInjection (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      ∃ p ∈ intervals, ∃ i : Nat, ∀ k l, p.1 ≤ k → k ≤ l → l ≤ p.2 →
        ((z k)[i]? = (z l)[i]? ↔ time k = time l) := by
  intro intervals lo hl bounds sorted many positive
  obtain ⟨p,hp,i,speed⟩ := coordinateSpeed xs ys n slack z time len step start finish
    intervals lo hl bounds sorted many positive
  refine ⟨p,hp,i,?_⟩
  intro k l pk kl lp
  obtain ⟨u,v,hu,hv,h⟩ := speed k l pk kl lp
  have last := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have mono := (chain k l kl (by omega)).1
  rw [hu,hv,Option.some.injEq]
  omega

theorem coordinateBetweenness (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      ∃ p ∈ intervals, ∃ i : Nat, ∀ k l r, p.1 ≤ k → k ≤ l → l ≤ r → r ≤ p.2 →
        ∀ u v w, (z k)[i]? = some u → (z l)[i]? = some v → (z r)[i]? = some w →
          (u ≤ v ∧ v ≤ w) ∨ (w ≤ v ∧ v ≤ u) := by
  intro intervals lo hl bounds sorted many positive
  obtain ⟨p,hp,i,x,y,_,_,tight⟩ := coordinateInterval xs ys n slack z time len step start finish
    intervals lo hl bounds sorted many positive
  refine ⟨p,hp,i,?_⟩
  intro k l r pk kl lr rp u v w hu hv hw
  have last := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have a := (chain k l kl (by omega)).1
  have b := (chain l r lr (by omega)).1
  have c := tight k u pk (by omega) hu
  have d := tight l v (by omega) (by omega) hv
  have e := tight r w (by omega) rp hw
  omega

theorem coordinateMidpoint (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      ∃ p ∈ intervals, ∃ i : Nat, ∀ k l r, p.1 ≤ k → k ≤ l → l ≤ r → r ≤ p.2 →
        ∀ u v w, (z k)[i]? = some u → (z l)[i]? = some v → (z r)[i]? = some w →
          (u + w = 2 * v ↔ time k + time r = 2 * time l) := by
  intro intervals lo hl bounds sorted many positive
  obtain ⟨p,hp,i,x,y,_,_,tight⟩ := coordinateInterval xs ys n slack z time len step start finish
    intervals lo hl bounds sorted many positive
  refine ⟨p,hp,i,?_⟩
  intro k l r pk kl lr rp u v w hu hv hw
  have last := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have a := (chain p.1 k pk (by omega)).1
  have b := (chain p.1 l (by omega) (by omega)).1
  have c := (chain p.1 r (by omega) (by omega)).1
  have d := tight k u pk (by omega) hu
  have e := tight l v (by omega) (by omega) hv
  have f := tight r w (by omega) rp hw
  omega

theorem coordinateEqualIncrements (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      ∃ p ∈ intervals, ∃ i : Nat, ∀ k l m r, p.1 ≤ k → k ≤ l → l ≤ m → m ≤ r → r ≤ p.2 →
        ∀ u v q w, (z k)[i]? = some u → (z l)[i]? = some v → (z m)[i]? = some q → (z r)[i]? = some w →
          (u + w = v + q ↔ time k + time r = time l + time m) := by
  intro intervals lo hl bounds sorted many positive
  obtain ⟨p,hp,i,x,y,_,_,tight⟩ := coordinateInterval xs ys n slack z time len step start finish
    intervals lo hl bounds sorted many positive
  refine ⟨p,hp,i,?_⟩
  intro k l m r pk kl lm mr rp u v q w hu hv hq hw
  have last := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have a := (chain p.1 k pk (by omega)).1
  have b := (chain p.1 l (by omega) (by omega)).1
  have c := (chain p.1 r (by omega) (by omega)).1
  have d := tight k u pk (by omega) hu
  have e := tight l v (by omega) (by omega) hv
  have mid := (chain p.1 m (by omega) (by omega)).1
  have val := tight m q (by omega) (by omega) hq
  have f := tight r w (by omega) rp hw
  omega

theorem coordinateAffineClock (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      ∃ p ∈ intervals, ∃ i : Nat, i < xs.length ∧
        ((∃ a b, ∀ k, p.1 ≤ k → k ≤ p.2 → ∃ v, (z k)[i]? = some v ∧ v + a = time k + b) ∨
         (∃ a, ∀ k, p.1 ≤ k → k ≤ p.2 → ∃ v, (z k)[i]? = some v ∧ v + time k = a)) := by
  intro intervals lo hl bounds sorted many positive
  obtain ⟨p,hp,i,x,y,hx,_,tight⟩ := coordinateInterval xs ys n slack z time len step start finish
    intervals lo hl bounds sorted many positive
  have idx : i < (z p.1).length := (List.getElem?_eq_some_iff.mp hx).choose
  rw [len] at idx
  have valid : ∀ k, i < (z k).length := fun k => by rw [len]; exact idx
  have last := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  refine ⟨p,hp,i,idx,?_⟩
  by_cases forward : x < y
  · left
    refine ⟨time p.1,x,?_⟩
    intro k pk kp
    have h := List.getElem?_eq_getElem (valid k)
    have t := tight k _ pk kp h
    have a := (chain p.1 k pk (by omega)).1
    exact ⟨_,h,by omega⟩
  · right
    refine ⟨x + time p.1,?_⟩
    intro k pk kp
    have h := List.getElem?_eq_getElem (valid k)
    have t := tight k _ pk kp h
    have a := (chain p.1 k pk (by omega)).1
    exact ⟨_,h,by omega⟩

theorem coordinateParityClock (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      slack < intervals.length →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      ∃ p ∈ intervals, ∃ i : Nat, i < xs.length ∧
        ∃ phase : Nat, phase < 2 ∧ ∀ k, p.1 ≤ k → k ≤ p.2 →
          ∃ v, (z k)[i]? = some v ∧ (v + time k) % 2 = phase := by
  intro intervals lo hl bounds sorted many positive
  obtain ⟨p,hp,i,hi,clock⟩ := coordinateAffineClock xs ys n slack z time len step start finish
    intervals lo hl bounds sorted many positive
  refine ⟨p,hp,i,hi,?_⟩
  rcases clock with ⟨a,b,h⟩ | ⟨a,h⟩
  · refine ⟨(a+b)%2,by omega,?_⟩
    intro k pk kp
    obtain ⟨v,hv,eq⟩ := h k pk kp
    exact ⟨v,hv,by omega⟩
  · refine ⟨a%2,by omega,?_⟩
    intro k pk kp
    obtain ⟨v,hv,eq⟩ := h k pk kp
    exact ⟨v,hv,by omega⟩

theorem parityChangeBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      (∀ p ∈ intervals, 0 < walkDistance (z p.1) (z p.2)) →
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length →
        ∃ k l u v, p.1 ≤ k ∧ k ≤ p.2 ∧ p.1 ≤ l ∧ l ≤ p.2 ∧
          (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
          (u + time k) % 2 ≠ (v + time l) % 2) →
      intervals.length ≤ slack := by
  intro intervals lo hl bounds sorted positive changes
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨p,hp,i,hi,phase,_,clock⟩ := coordinateParityClock xs ys n slack z time len step
    start finish intervals lo hl bounds sorted many positive
  obtain ⟨k,l,u,v,pk,kp,pl,lp,hu,hv,ne⟩ := changes p hp i hi
  obtain ⟨x,hx,ex⟩ := clock k pk kp
  obtain ⟨y,hy,ey⟩ := clock l pl lp
  have ux := Option.some.inj (hu.symm.trans hx)
  have vy := Option.some.inj (hv.symm.trans hy)
  exact ne (by rw [ux,vy,ex,ey])

theorem orderedParityBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length →
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length →
        ∃ k l u v, p.1 ≤ k ∧ k ≤ l ∧ l ≤ p.2 ∧
          (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
          (u + time k) % 2 ≠ (v + time l) % 2) →
      intervals.length ≤ slack := by
  intro intervals lo hl bounds sorted nonempty changes
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨p,hp,i,hi,clock⟩ := exactCoordinateOfManyIntervals xs ys n slack z time len step
    start finish intervals lo hl bounds sorted nonempty many
  obtain ⟨k,l,u,v,pk,kl,lp,hu,hv,ne⟩ := changes p hp i hi
  obtain ⟨x,y,hx,hy,lower⟩ := clock k l pk kl lp
  have ux := Option.some.inj (hu.symm.trans hx)
  have vy := Option.some.inj (hv.symm.trans hy)
  have last := (bounds p hp).2.2
  have chain := chainSlack xs ys n slack z time len step start finish
  have upper := (chain k l kl (by omega)).1
  have coord := coordinateDistanceBound
  have dist := coord _ _ i _ _ hu hv
  omega

theorem parityRoundedDeficitBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l u v,
        p.1 ≤ k ∧ k ≤ l ∧ l ≤ p.2 ∧ (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
        max (u-v) (v-u) + time k + cost p ≤ time l ∧
        (u + time k + cost p) % 2 ≠ (v + time l) % 2) →
      (intervals.map cost).sum + intervals.length ≤ slack := by
  intro intervals lo hl bounds sorted nonempty cost slow
  have total : ∀ ps : List (Nat × Nat),
      (ps.map (fun p => cost p + 1)).sum = (ps.map cost).sum + ps.length := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih]
      omega
  rw [← total]
  apply coordinateDeficitBudget xs ys n slack z time len step start finish intervals lo hl
    bounds sorted nonempty
  intro p hp i hi
  obtain ⟨k,l,u,v,pk,kl,lp,hu,hv,low,parity⟩ := slow p hp i hi
  exact ⟨k,l,u,v,pk,kl,lp,hu,hv,by omega⟩

theorem mixedParityDeficitBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      ∀ bonus : Nat × Nat → Bool,
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l u v,
        p.1 ≤ k ∧ k ≤ l ∧ l ≤ p.2 ∧ (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
        max (u-v) (v-u) + time k + cost p ≤ time l ∧
        (bonus p = true → (u + time k + cost p) % 2 ≠ (v + time l) % 2)) →
      (intervals.map cost).sum + (intervals.filter bonus).length ≤ slack := by
  intro intervals lo hl bounds sorted nonempty cost bonus slow
  have total : ∀ ps : List (Nat × Nat),
      (ps.map (fun p => cost p + (if bonus p then 1 else 0))).sum =
        (ps.map cost).sum + (ps.filter bonus).length := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
      cases h : bonus p <;> simp [List.filter,h] <;> omega
  rw [← total]
  apply coordinateDeficitBudget xs ys n slack z time len step start finish intervals lo hl
    bounds sorted nonempty
  intro p hp i hi
  obtain ⟨k,l,u,v,pk,kl,lp,hu,hv,low,parity⟩ := slow p hp i hi
  refine ⟨k,l,u,v,pk,kl,lp,hu,hv,?_⟩
  split
  · rename_i h
    have := parity h
    omega
  · omega

theorem twoStageDeficitBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      ∀ extra : Nat × Nat → Nat,
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l r u v w,
        p.1 ≤ k ∧ k ≤ l ∧ l ≤ r ∧ r ≤ p.2 ∧
        (z k)[i]? = some u ∧ (z l)[i]? = some v ∧ (z r)[i]? = some w ∧
        max (u-v) (v-u) + time k + cost p ≤ time l ∧
        max (v-w) (w-v) + time l + extra p ≤ time r) →
      (intervals.map cost).sum + (intervals.map extra).sum ≤ slack := by
  intro intervals lo hl bounds sorted nonempty cost extra slow
  have total : ∀ ps : List (Nat × Nat),
      (ps.map (fun p => cost p + extra p)).sum =
        (ps.map cost).sum + (ps.map extra).sum := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih]
      omega
  rw [← total]
  apply coordinateDeficitBudget xs ys n slack z time len step start finish intervals lo hl
    bounds sorted nonempty
  intro p hp i hi
  obtain ⟨k,l,r,u,v,w,pk,kl,lr,rp,hu,_,hw,h,j⟩ := slow p hp i hi
  exact ⟨k,r,u,w,pk,Nat.le_trans kl lr,rp,hu,hw,by omega⟩

/-- A coordinate may have its own subdivision and loss on each segment. -/
inductive DeficitChain (time : Nat → Nat) (value : Nat → Option Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | single {k l u v d : Nat} (order : k ≤ l) (a : value k = some u) (b : value l = some v)
      (loss : max (u-v) (v-u) + time k + d ≤ time l) : DeficitChain time value k u l v d
  | join {k l r u v w d e : Nat} (first : DeficitChain time value k u l v d)
      (second : DeficitChain time value l v r w e) : DeficitChain time value k u r w (d+e)

theorem DeficitChain.bound {time : Nat → Nat} {value : Nat → Option Nat} {k l u v d : Nat}
    (h : DeficitChain time value k u l v d) : max (u-v) (v-u) + time k + d ≤ time l := by
  induction h with
  | single _ _ _ loss => exact loss
  | join _ _ ih jh => omega

theorem DeficitChain.endpoints {time : Nat → Nat} {value : Nat → Option Nat}
    {k l u v d : Nat} (h : DeficitChain time value k u l v d) :
    k ≤ l ∧ value k = some u ∧ value l = some v := by
  induction h with
  | single order a b _ => exact ⟨order,a,b⟩
  | join _ _ first second =>
    exact ⟨Nat.le_trans first.1 second.1,first.2.1,second.2.2⟩

/-- Joining at v recovers twice its distance outside the interval spanned by u and w. -/
theorem DeficitChain.joinWithTurn {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w d e : Nat} (a : DeficitChain time value k u l v d)
    (b : DeficitChain time value l v r w e) :
    DeficitChain time value k u r w
      (d + e + 2 * ((v - max u w) + (min u w - v))) := by
  obtain ⟨order,left,right⟩ := (a.join b).endpoints
  apply DeficitChain.single order left right
  have ha := a.bound
  have hb := b.bound
  omega

theorem multiStageDeficitBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l u v,
        p.1 ≤ k ∧ k ≤ l ∧ l ≤ p.2 ∧ (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
        DeficitChain time (fun j => (z j)[i]?) k u l v (cost p)) →
      (intervals.map cost).sum ≤ slack := by
  intro intervals lo hl bounds sorted nonempty cost slow
  apply coordinateDeficitBudget xs ys n slack z time len step start finish intervals lo hl
    bounds sorted nonempty
  intro p hp i hi
  obtain ⟨k,l,u,v,pk,kl,lp,hu,hv,chain⟩ := slow p hp i hi
  exact ⟨k,l,u,v,pk,kl,lp,hu,hv,chain.bound⟩

theorem chainExcursionBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      ∀ excursion : Nat × Nat → Nat,
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l r u v w d e,
        p.1 ≤ k ∧ k ≤ l ∧ l ≤ r ∧ r ≤ p.2 ∧
        (z k)[i]? = some u ∧ (z r)[i]? = some w ∧
        DeficitChain time (fun j => (z j)[i]?) k u l v d ∧
        DeficitChain time (fun j => (z j)[i]?) l v r w e ∧
        cost p ≤ d + e ∧ (v + excursion p ≤ min u w ∨ max u w + excursion p ≤ v)) →
      (intervals.map (fun p => cost p + 2 * excursion p)).sum ≤ slack := by
  intro intervals lo hl bounds sorted nonempty cost excursion slow
  apply coordinateDeficitBudget xs ys n slack z time len step start finish intervals lo hl
    bounds sorted nonempty
  intro p hp i hi
  obtain ⟨k,l,r,u,v,w,d,e,pk,kl,lr,rp,hu,hw,h,j,paid,turn⟩ := slow p hp i hi
  have first := h.bound
  have second := j.bound
  exact ⟨k,r,u,w,pk,Nat.le_trans kl lr,rp,hu,hw,by omega⟩

/-- Record total upward and downward travel separately across any
finite subdivision, together with the sum of segment losses. -/
inductive TravelChain (time : Nat → Nat) (value : Nat → Option Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | single {k l u v d : Nat} (order : k ≤ l) (a : value k = some u) (b : value l = some v)
      (loss : max (u-v) (v-u) + time k + d ≤ time l) :
      TravelChain time value k u l v (v-u) (u-v) d
  | join {k l r u v w a b c d e f : Nat}
      (first : TravelChain time value k u l v a b e)
      (second : TravelChain time value l v r w c d f) :
      TravelChain time value k u r w (a+c) (b+d) (e+f)

theorem TravelChain.accounting {time : Nat → Nat} {value : Nat → Option Nat}
    {k l u v up down loss : Nat} (h : TravelChain time value k u l v up down loss) :
    u + up = v + down ∧ time k + up + down + loss ≤ time l := by
  induction h with
  | single _ _ _ low => omega
  | join _ _ first second => omega

theorem chainReversalBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      ∀ reversal : Nat × Nat → Nat,
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l u v up down loss,
        p.1 ≤ k ∧ k ≤ l ∧ l ≤ p.2 ∧ (z k)[i]? = some u ∧ (z l)[i]? = some v ∧
        TravelChain time (fun j => (z j)[i]?) k u l v up down loss ∧
        cost p ≤ loss ∧ reversal p ≤ min up down) →
      (intervals.map (fun p => cost p + 2 * reversal p)).sum ≤ slack := by
  intro intervals lo hl bounds sorted nonempty cost reversal slow
  apply coordinateDeficitBudget xs ys n slack z time len step start finish intervals lo hl
    bounds sorted nonempty
  intro p hp i hi
  obtain ⟨k,l,u,v,up,down,loss,pk,kl,lp,hu,hv,chain,paid,turn⟩ := slow p hp i hi
  have h := chain.accounting
  exact ⟨k,l,u,v,pk,kl,lp,hu,hv,by omega⟩

theorem TravelChain.toDeficit {time : Nat → Nat} {value : Nat → Option Nat}
    {k l u v up down loss : Nat} (chain : TravelChain time value k u l v up down loss)
    {cost : Nat} (paid : cost ≤ loss + 2 * min up down) :
    DeficitChain time value k u l v cost := by
  have ends : ∀ {value : Nat → Option Nat} {k l u v up down loss : Nat},
      TravelChain time value k u l v up down loss →
        k ≤ l ∧ value k = some u ∧ value l = some v := by
    intro value k l u v up down loss h
    induction h with
    | single order a b _ => exact ⟨order,a,b⟩
    | join _ _ first second =>
      exact ⟨Nat.le_trans first.1 second.1,first.2.1,second.2.2⟩
  obtain ⟨kl,hu,hv⟩ := ends chain
  have h := chain.accounting
  exact .single kl hu hv (by omega)

theorem combinedTravelBudget (xs ys : List Nat) (n slack : Nat) (z : Nat → List Nat)
    (time : Nat → Nat) (len : ∀ i, (z i).length = xs.length)
    (step : ∀ i, i < n → walkDistance (z i) (z (i+1)) + time i ≤ time (i+1))
    (start : walkDistance xs (z 0) ≤ time 0)
    (finish : walkDistance (z n) ys + time n ≤ walkDistance xs ys + slack) :
    ∀ intervals : List (Nat × Nat), ∀ lo, lo ≤ n →
      (∀ p ∈ intervals, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n) →
      intervals.Pairwise (fun p q => p.2 ≤ q.1) →
      0 < xs.length → ∀ cost : Nat × Nat → Nat,
      (∀ p ∈ intervals, ∀ i : Nat, i < xs.length → ∃ k l u v up down loss,
        p.1 ≤ k ∧ l ≤ p.2 ∧
        TravelChain time (fun j => (z j)[i]?) k u l v up down loss ∧
        cost p ≤ loss + 2 * min up down) →
      (intervals.map cost).sum ≤ slack := by
  intro intervals lo hl bounds sorted nonempty cost slow
  apply multiStageDeficitBudget xs ys n slack z time len step start finish intervals lo hl
    bounds sorted nonempty
  intro p hp i hi
  obtain ⟨k,l,u,v,up,down,loss,pk,lp,chain,paid⟩ := slow p hp i hi
  have deficit := chain.toDeficit paid
  obtain ⟨kl,hu,hv⟩ := deficit.endpoints
  exact ⟨k,l,u,v,pk,kl,lp,hu,hv,deficit⟩

theorem TravelChain.exactDeficit {time : Nat → Nat} {value : Nat → Option Nat}
    {k l u v up down loss : Nat} (chain : TravelChain time value k u l v up down loss)
    (tight : time k + up + down + loss = time l) (d : Nat) :
    DeficitChain time value k u l v d ↔ d ≤ loss + 2 * min up down := by
  constructor
  · intro deficit
    have bound := deficit.bound
    have balance := chain.accounting
    omega
  · exact chain.toDeficit

/-- Absorb any unused time without changing either direction of travel. -/
theorem TravelChain.saturate {time : Nat → Nat} {value : Nat → Option Nat}
    {k l u v up down loss : Nat} (chain : TravelChain time value k u l v up down loss) :
    ∃ d, loss ≤ d ∧ TravelChain time value k u l v up down d ∧
      time k + up + down + d = time l := by
  induction chain with
  | @single k l u v d order a b low =>
    exact ⟨time l - (time k + (v-u) + (u-v)), by omega,
      .single order a b (by omega), by omega⟩
  | join _ _ ih jh =>
    obtain ⟨d,hd,p,hp⟩ := ih
    obtain ⟨e,he,q,hq⟩ := jh
    exact ⟨d+e, by omega, .join p q, by omega⟩

theorem TravelChain.weaken {time : Nat → Nat} {value : Nat → Option Nat}
    {k l u v up down loss : Nat} (chain : TravelChain time value k u l v up down loss)
    (d : Nat) (le : d ≤ loss) : TravelChain time value k u l v up down d := by
  induction chain generalizing d with
  | single order a b low => exact .single order a b (by omega)
  | @join k l r u v w a b c f x y _ _ ih jh =>
    have split : d = min d x + (d-x) := by omega
    exact split.symm ▸ TravelChain.join (ih (min d x) (by omega)) (jh (d-x) (by omega))

/-- Once the directional totals are realizable, every loss up to the time
    budget is realizable with the same totals. -/
theorem TravelChain.lossSpectrum {time : Nat → Nat} {value : Nat → Option Nat}
    {k l u v up down loss : Nat} (chain : TravelChain time value k u l v up down loss)
    (d : Nat) : TravelChain time value k u l v up down d ↔
      time k + up + down + d ≤ time l := by
  constructor
  · exact fun h => h.accounting.2
  · intro bound
    obtain ⟨e,_,full,tight⟩ := chain.saturate
    exact full.weaken d (by omega)

/-- Any affordable loss for the concatenation can be apportioned between
    the two given pieces without changing their directional totals. -/
theorem TravelChain.splitLoss {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w a b c d e f : Nat}
    (left : TravelChain time value k u l v a b e)
    (right : TravelChain time value l v r w c d f) (loss : Nat) :
    TravelChain time value k u r w (a+c) (b+d) loss ↔
      ∃ x y, loss = x+y ∧ TravelChain time value k u l v a b x ∧
        TravelChain time value l v r w c d y := by
  constructor
  · intro h
    have total := h.accounting
    have first := left.accounting
    have second := right.accounting
    let x := min loss (time l - (time k + a + b))
    refine ⟨x,loss-x,?_,(left.lossSpectrum _).mpr ?_,(right.lossSpectrum _).mpr ?_⟩
    all_goals unfold x; omega
  · rintro ⟨x,y,rfl,h,j⟩
    exact .join h j

/-- The possible left allocations form a closed integer interval. -/
theorem TravelChain.allocationInterval {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w a b c d e f : Nat}
    (left : TravelChain time value k u l v a b e)
    (right : TravelChain time value l v r w c d f) (loss x : Nat) :
    (∃ y, loss = x+y ∧ TravelChain time value k u l v a b x ∧
      TravelChain time value l v r w c d y) ↔
    loss - (time r - (time l + c + d)) ≤ x ∧
      x ≤ min loss (time l - (time k + a + b)) := by
  have first := left.accounting
  have second := right.accounting
  constructor
  · rintro ⟨y,eq,h,j⟩
    have hx := h.accounting
    have hy := j.accounting
    omega
  · intro bounds
    exact ⟨loss-x, by omega, (left.lossSpectrum x).mpr (by omega),
      (right.lossSpectrum _).mpr (by omega)⟩

/-- With positive capacity on both sides, only an empty or full
    budget forces a unique split. -/
theorem TravelChain.uniqueAllocation {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w a b c d e f loss : Nat}
    (left : TravelChain time value k u l v a b e)
    (right : TravelChain time value l v r w c d f)
    (whole : TravelChain time value k u r w (a+c) (b+d) loss) :
    let A := time l - (time k + a + b)
    let B := time r - (time l + c + d)
    let possible := fun x => ∃ y, loss = x+y ∧ TravelChain time value k u l v a b x ∧
      TravelChain time value l v r w c d y
    (∀ x y, possible x → possible y → x = y) ↔
      A = 0 ∨ B = 0 ∨ loss = 0 ∨ loss = A+B := by
  intro A B possible
  have fit : loss ≤ A+B := by
    have h := whole.accounting
    unfold A B
    omega
  have interval : ∀ x, possible x ↔ loss-B ≤ x ∧ x ≤ min loss A :=
    left.allocationInterval right loss
  constructor
  · intro unique
    have eq := unique (loss-B) (min loss A)
      ((interval _).mpr (by omega)) ((interval _).mpr (by omega))
    omega
  · intro edge x y hx hy
    have px := (interval x).mp hx
    have py := (interval y).mp hy
    omega

theorem TravelChain.allocationDiameter {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w a b c d e f loss : Nat}
    (left : TravelChain time value k u l v a b e)
    (right : TravelChain time value l v r w c d f)
    (whole : TravelChain time value k u r w (a+c) (b+d) loss) :
    let A := time l - (time k + a + b)
    let B := time r - (time l + c + d)
    let possible := fun x => ∃ y, loss = x+y ∧ TravelChain time value k u l v a b x ∧
      TravelChain time value l v r w c d y
    let width := min (min A B) (min loss (A+B-loss))
    ∃ x, ∀ y, possible y ↔ x ≤ y ∧ y ≤ x + width := by
  intro A B possible width
  have fit : loss ≤ A+B := by
    have h := whole.accounting
    unfold A B
    omega
  refine ⟨loss-B, ?_⟩
  intro y
  have interval : possible y ↔ loss-B ≤ y ∧ y ≤ min loss A :=
    left.allocationInterval right loss y
  have top : min loss A = loss-B + width := by
    unfold width
    omega
  rw [top] at interval
  exact interval

/-- Transfer the same amount between two allocations in opposite directions,
    preserving both totals and the aggregate loss of each piece. -/
theorem TravelChain.symmetricExchange {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w a b c d x y X Y : Nat}
    (_lx : TravelChain time value k u l v a b x)
    (ry : TravelChain time value l v r w c d y)
    (lX : TravelChain time value k u l v a b X)
    (_rY : TravelChain time value l v r w c d Y)
    (same : x+y = X+Y) (t : Nat) (bound : x+t ≤ X) :
    TravelChain time value k u l v a b (x+t) ∧
    TravelChain time value l v r w c d (y-t) ∧
    TravelChain time value k u l v a b (X-t) ∧
    TravelChain time value l v r w c d (Y+t) ∧
    x+t+(y-t) = x+y ∧ X-t+(Y+t) = X+Y := by
  exact ⟨lX.weaken _ bound, ry.weaken _ (by omega), lX.weaken _ (by omega),
    ry.weaken _ (by omega), by omega, by omega⟩

/-- The smallest possible peak loss is the larger of the rounded
    half-total and the loss forced onto either piece by the other. -/
theorem TravelChain.peakThreshold {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w a b c d e f loss : Nat}
    (left : TravelChain time value k u l v a b e)
    (right : TravelChain time value l v r w c d f)
    (whole : TravelChain time value k u r w (a+c) (b+d) loss) (cap : Nat) :
    let A := time l - (time k + a + b)
    let B := time r - (time l + c + d)
    (∃ x y, loss = x+y ∧ x ≤ cap ∧ y ≤ cap ∧
      TravelChain time value k u l v a b x ∧ TravelChain time value l v r w c d y) ↔
      max ((loss+1)/2) (loss - min A B) ≤ cap := by
  intro A B
  have fit : loss ≤ A+B := by
    have h := whole.accounting
    unfold A B
    omega
  constructor
  · rintro ⟨x,y,eq,hx,hy,p,q⟩
    have h : loss-B ≤ x ∧ x ≤ min loss A :=
      (left.allocationInterval right loss x).mp ⟨y,eq,p,q⟩
    omega
  · intro h
    let x := min cap (min loss A)
    have ok : loss-B ≤ x ∧ x ≤ min loss A := by unfold x; omega
    obtain ⟨y,eq,p,q⟩ := (left.allocationInterval right loss x).mpr ok
    exact ⟨x,y,eq,by unfold x; omega,by unfold x at eq; omega,p,q⟩

theorem TravelChain.imbalanceThreshold {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w a b c d e f loss : Nat}
    (left : TravelChain time value k u l v a b e)
    (right : TravelChain time value l v r w c d f)
    (whole : TravelChain time value k u r w (a+c) (b+d) loss) (gap : Nat) :
    let A := time l - (time k + a + b)
    let B := time r - (time l + c + d)
    (∃ x y, loss = x+y ∧ x ≤ y+gap ∧ y ≤ x+gap ∧
      TravelChain time value k u l v a b x ∧ TravelChain time value l v r w c d y) ↔
      max (loss % 2) (loss - 2 * min A B) ≤ gap := by
  intro A B
  have peak := left.peakThreshold right whole ((loss+gap)/2)
  constructor
  · rintro ⟨x,y,h,p,q,lx,ry⟩
    have bound : max ((loss+1)/2) (loss - min A B) ≤ (loss+gap)/2 :=
      peak.mp ⟨x,y,h,by omega,by omega,lx,ry⟩
    omega
  · intro h
    have bound : max ((loss+1)/2) (loss - min A B) ≤ (loss+gap)/2 := by omega
    obtain ⟨x,y,eq,hx,hy,lx,ry⟩ := peak.mpr bound
    exact ⟨x,y,eq,by omega,by omega,lx,ry⟩

theorem TravelChain.imbalanceSpectrum {time : Nat → Nat} {value : Nat → Option Nat}
    {k l r u v w a b c d e f : Nat}
    (left : TravelChain time value k u l v a b e)
    (right : TravelChain time value l v r w c d f)
    (loss gap : Nat) :
    let A := time l - (time k + a + b)
    let B := time r - (time l + c + d)
    (∃ x y, loss = x+y ∧ (x+gap = y ∨ y+gap = x) ∧
      TravelChain time value k u l v a b x ∧ TravelChain time value l v r w c d y) ↔
      gap ≤ loss ∧ gap % 2 = loss % 2 ∧
      loss ≤ 2 * min A B + gap ∧ loss + gap ≤ 2 * max A B := by
  intro A B
  have first := left.accounting
  have second := right.accounting
  have L : ∀ x, TravelChain time value k u l v a b x ↔ x ≤ A := by
    intro x
    rw [left.lossSpectrum]
    unfold A
    omega
  have R : ∀ y, TravelChain time value l v r w c d y ↔ y ≤ B := by
    intro y
    rw [right.lossSpectrum]
    unfold B
    omega
  constructor
  · rintro ⟨x,y,eq,dist,h,j⟩
    have hx := (L x).mp h
    have hy := (R y).mp j
    omega
  · intro bounds
    by_cases h : A ≤ B
    · exact ⟨(loss-gap)/2,(loss+gap)/2,by omega,Or.inl (by omega),
        (L _).mpr (by omega),(R _).mpr (by omega)⟩
    · exact ⟨(loss+gap)/2,(loss-gap)/2,by omega,Or.inr (by omega),
        (L _).mpr (by omega),(R _).mpr (by omega)⟩

/-- A common per-piece cap for three consecutive pieces is feasible
    exactly when the sum of the truncated capacities covers the loss. -/
theorem TravelChain.threeCaps {time : Nat → Nat} {value : Nat → Option Nat}
    {i j k l u v w z a b c d e f p q r : Nat}
    (first : TravelChain time value i u j v a b p)
    (second : TravelChain time value j v k w c d q)
    (third : TravelChain time value k w l z e f r) (loss cap : Nat) :
    let A := min cap (time j - (time i + a + b))
    let B := min cap (time k - (time j + c + d))
    let C := min cap (time l - (time k + e + f))
    (∃ x y t, loss = x+y+t ∧ x ≤ cap ∧ y ≤ cap ∧ t ≤ cap ∧
      TravelChain time value i u j v a b x ∧ TravelChain time value j v k w c d y ∧
      TravelChain time value k w l z e f t) ↔ loss ≤ A+B+C := by
  intro A B C
  have h := first.accounting
  have g := second.accounting
  have m := third.accounting
  have ha : ∀ x, x ≤ A ↔ x ≤ cap ∧ TravelChain time value i u j v a b x := by
    intro x
    rw [first.lossSpectrum]
    unfold A
    omega
  have hb : ∀ y, y ≤ B ↔ y ≤ cap ∧ TravelChain time value j v k w c d y := by
    intro y
    rw [second.lossSpectrum]
    unfold B
    omega
  have hc : ∀ t, t ≤ C ↔ t ≤ cap ∧ TravelChain time value k w l z e f t := by
    intro t
    rw [third.lossSpectrum]
    unfold C
    omega
  constructor
  · rintro ⟨x,y,t,eq,hx,hy,ht,X,Y,T⟩
    rw [eq]
    exact Nat.add_le_add (Nat.add_le_add ((ha x).mpr ⟨hx,X⟩) ((hb y).mpr ⟨hy,Y⟩))
      ((hc t).mpr ⟨ht,T⟩)
  · intro fit
    let x := min loss A
    let y := min (loss-x) B
    obtain ⟨hx,X⟩ := (ha x).mp (Nat.min_le_right _ _)
    obtain ⟨hy,Y⟩ := (hb y).mp (Nat.min_le_right _ _)
    obtain ⟨ht,T⟩ := (hc (loss-x-y)).mp (by unfold y x; omega)
    exact ⟨x,y,loss-x-y,by unfold y x; omega,hx,hy,ht,X,Y,T⟩

inductive LossAssignment (cap : Nat) : List ((Nat → Prop) × Nat) → List Nat → Prop where
  | nil : LossAssignment cap [] []
  | cons {p : (Nat → Prop) × Nat} {x ps xs} (ok : p.1 x ∧ x ≤ cap)
      (rest : LossAssignment cap ps xs) : LossAssignment cap (p::ps) (x::xs)

/-- Exact capped loss criterion for an arbitrary list of pieces.
    Each predicate describes the admissible losses on its own piece. -/
theorem cappedAllocation (pieces : List ((Nat → Prop) × Nat)) (cap loss : Nat)
    (spectrum : ∀ p ∈ pieces, ∀ x, p.1 x ↔ x ≤ p.2) :
    (∃ xs : List Nat, xs.sum = loss ∧
      LossAssignment cap pieces xs) ↔
    loss ≤ (pieces.map (fun p => min cap p.2)).sum := by
  induction pieces generalizing loss with
  | nil =>
    constructor
    · rintro ⟨xs,eq,h⟩
      cases h
      exact Nat.le_of_eq eq.symm
    · intro h
      exact ⟨[],(Nat.eq_zero_of_le_zero h).symm,.nil⟩
  | cons p ps ih =>
    have tail := fun n => ih n (fun q mem => spectrum q (List.mem_cons_of_mem _ mem))
    have head := spectrum p (by simp)
    simp only [List.map_cons,List.sum_cons]
    constructor
    · rintro ⟨xs,eq,h⟩
      cases h with
      | cons hx rest =>
        rw [← eq, List.sum_cons]
        exact Nat.add_le_add (Nat.le_min.mpr ⟨hx.2,(head _).mp hx.1⟩)
          ((tail _).mp ⟨_,rfl,rest⟩)
    · intro h
      let x := min loss (min cap p.2)
      obtain ⟨xs,eq,rest⟩ := (tail (loss-x)).mpr (by unfold x; omega)
      exact ⟨x::xs,by rw [List.sum_cons,eq]; unfold x; omega,
        .cons ⟨(head x).mpr (by unfold x; omega),by unfold x; omega⟩ rest⟩

/-- Excess over the capacity at the preceding cap forces at least
    that many pieces to attain the current cap. -/
theorem LossAssignment.peakCount {ps : List ((Nat → Prop) × Nat)}
    {xs : List Nat} {cap : Nat} (h : LossAssignment (cap+1) ps xs)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2) :
    xs.sum ≤ xs.count (cap+1) + (ps.map (fun p => min cap p.2)).sum := by
  induction h with
  | nil => simp
  | @cons p x ps xs ok rest ih =>
    have bound := (spec p (by simp) x).mp ok.1
    have tail := ih (fun q m => spec q (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq]
    split <;> omega

theorem peakCountAttained (ps : List ((Nat → Prop) × Nat)) (cap loss : Nat)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2)
    (fit : loss ≤ (ps.map (fun p => min (cap+1) p.2)).sum) :
    ∃ xs, LossAssignment (cap+1) ps xs ∧ xs.sum = loss ∧
      xs.count (cap+1) = loss - (ps.map (fun p => min cap p.2)).sum := by
  induction ps generalizing loss with
  | nil =>
    simp at fit
    exact ⟨[],.nil,by simp [fit],by simp [fit]⟩
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons] at fit ⊢
    have head := spec p (by simp)
    have tail := fun n => ih n (fun q m => spec q (List.mem_cons_of_mem _ m))
    by_cases h : loss ≤ min cap p.2 + (ps.map (fun q => min (cap+1) q.2)).sum
    · let x := min loss (min cap p.2)
      obtain ⟨xs,ok,eq,c⟩ := tail (loss-x) (by unfold x; omega)
      have ne : x ≠ cap+1 := by unfold x; omega
      refine ⟨x::xs,.cons ⟨(head x).mpr (by unfold x; omega),by unfold x; omega⟩ ok,?_,?_⟩
      · rw [List.sum_cons,eq]; unfold x; omega
      · simp only [List.count_cons,beq_iff_eq,ne,ite_false,c]
        unfold x
        omega
    · have mono : (ps.map (fun q => min cap q.2)).sum ≤
          (ps.map (fun q => min (cap+1) q.2)).sum := by
        clear tail ih fit h spec head
        induction ps with
        | nil => simp
        | cons q qs H => simp only [List.map_cons,List.sum_cons]; omega
      obtain ⟨xs,ok,eq,c⟩ := tail (loss-(cap+1)) (by omega)
      refine ⟨(cap+1)::xs,.cons ⟨(head _).mpr (by omega),Nat.le_refl _⟩ ok,?_,?_⟩
      · rw [List.sum_cons,eq]; omega
      · simp only [List.count_cons,beq_iff_eq,ite_true,c]
        omega

/-- A limit on the number of peak pieces adds exactly one extra
    capacity inequality to the uncoupled allocation problem. -/
theorem peakQuota (ps : List ((Nat → Prop) × Nat)) (cap loss quota : Nat)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2) :
    (∃ xs, LossAssignment (cap+1) ps xs ∧ xs.sum = loss ∧ xs.count (cap+1) ≤ quota) ↔
      loss ≤ (ps.map (fun p => min (cap+1) p.2)).sum ∧
      loss ≤ quota + (ps.map (fun p => min cap p.2)).sum := by
  constructor
  · rintro ⟨xs,h,eq,limit⟩
    have bound := h.peakCount spec
    exact ⟨(cappedAllocation ps (cap+1) loss spec).mp ⟨xs,eq,h⟩,by omega⟩
  · rintro ⟨fit,bound⟩
    obtain ⟨xs,h,eq,peaks⟩ := peakCountAttained ps cap loss spec fit
    exact ⟨xs,h,eq,by omega⟩

/-- For a fixed quota, the capacity gained at the final level is
    the smaller of the quota and the number of eligible pieces. -/
theorem quotaCapacity (ps : List ((Nat → Prop) × Nat)) (cap loss quota : Nat)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2) :
    (∃ xs, LossAssignment (cap+1) ps xs ∧ xs.sum = loss ∧ xs.count (cap+1) ≤ quota) ↔
      loss ≤ (ps.map (fun p => min cap p.2)).sum +
        min quota (ps.filter (fun p => decide (cap < p.2))).length := by
  rw [peakQuota ps cap loss quota spec]
  have increment : (ps.map (fun p => min (cap+1) p.2)).sum =
      (ps.map (fun p => min cap p.2)).sum +
      (ps.filter (fun p => decide (cap < p.2))).length := by
    clear spec
    induction ps with
    | nil => simp
    | cons p ps ih =>
      by_cases h : cap < p.2
      · simp only [List.map_cons,List.sum_cons,List.filter_cons,h,decide_true,
          ite_true,List.length_cons,ih]
        omega
      · simp only [List.map_cons,List.sum_cons,List.filter_cons,h,decide_false,
          Bool.false_eq_true,ite_false,ih]
        omega
  omega

/-- Exhausting the baseline plus the peak quota forces every
    piece to attain its baseline after truncation. -/
theorem LossAssignment.fullQuota {cap quota : Nat}
    {ps : List ((Nat → Prop) × Nat)} {xs : List Nat}
    (h : LossAssignment (cap+1) ps xs)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2)
    (limit : xs.count (cap+1) ≤ quota)
    (full : xs.sum = (ps.map (fun p => min cap p.2)).sum + quota) :
    xs.count (cap+1) = quota ∧
      xs.map (fun x => min cap x) = ps.map (fun p => min cap p.2) := by
  have bound := h.peakCount spec
  have eq : xs.count (cap+1) = quota := by omega
  refine ⟨eq,?_⟩
  clear limit bound
  induction h generalizing quota with
  | nil => rfl
  | @cons p x ps xs ok rest ih =>
    have tail := fun q m => spec q (List.mem_cons_of_mem _ m)
    have hx := (spec p (by simp) x).mp ok.1
    have ht := rest.peakCount tail
    simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq] at full eq ⊢
    have tight : xs.sum = (ps.map (fun q => min cap q.2)).sum + xs.count (cap+1) := by
      split at eq <;> omega
    rw [ih tail tight rfl]
    have same : min cap x = min cap p.2 := by split at eq <;> omega
    rw [same]

/-- Each unit of slack is either an unused peak slot or a unit
    missing from a truncated piece. -/
theorem LossAssignment.slackIdentity {cap quota : Nat}
    {ps : List ((Nat → Prop) × Nat)} {xs : List Nat}
    (h : LossAssignment (cap+1) ps xs)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2)
    (limit : xs.count (cap+1) ≤ quota) :
    (ps.map (fun p => min cap p.2)).sum + quota - xs.sum =
      (quota - xs.count (cap+1)) +
        (List.zipWith (fun p x => min cap p.2 - x) ps xs).sum := by
  induction h generalizing quota with
  | nil => simp
  | @cons p x ps xs ok rest ih =>
    have tail := fun q m => spec q (List.mem_cons_of_mem _ m)
    have hx := (spec p (by simp) x).mp ok.1
    have ht := rest.peakCount tail
    simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,
      List.zipWith_cons_cons] at limit ⊢
    have eq := ih tail (show xs.count (cap+1) ≤ quota by omega)
    split at limit <;> split <;> omega

theorem thresholdRemainder (ds : List Nat) (d : Nat) :
    ds.sum = d * (ds.filter (fun n => decide (d ≤ n))).length +
      (ds.map (fun n => if d ≤ n then n-d else n)).sum := by
  induction ds with
  | nil => simp
  | cons n ns ih =>
    by_cases le : d ≤ n <;>
      simp [le,Nat.mul_succ] <;> omega

/-- Near saturation, count the pieces missing at least d units
    from their own capped baseline. -/
theorem LossAssignment.shortfallCount {cap quota : Nat}
    {ps : List ((Nat → Prop) × Nat)} {xs : List Nat}
    (h : LossAssignment (cap+1) ps xs)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2)
    (limit : xs.count (cap+1) ≤ quota) (d : Nat) :
    let deficits := List.zipWith (fun p x => min cap p.2 - x) ps xs
    (quota - xs.count (cap+1)) + d * (deficits.filter (fun n => decide (d ≤ n))).length ≤
      (ps.map (fun p => min cap p.2)).sum + quota - xs.sum := by
  intro deficits
  rw [h.slackIdentity spec limit]
  have eq := thresholdRemainder deficits d
  exact Nat.add_le_add_left (by omega :
    d * (deficits.filter (fun n => decide (d ≤ n))).length ≤ deficits.sum) _

theorem thresholdSharp (ds : List Nat) (d : Nat) :
    d * (ds.filter (fun n => decide (d ≤ n))).length = ds.sum ↔
      ∀ n ∈ ds, n = 0 ∨ n = d := by
  induction ds with
  | nil => simp
  | cons n ns ih =>
    have bound := thresholdRemainder ns d
    rw [List.forall_mem_cons, ← ih]
    by_cases le : d ≤ n
    · simp only [List.filter_cons,le,decide_true,ite_true,List.length_cons,
        Nat.mul_succ,List.sum_cons]
      omega
    · simp only [List.filter_cons,le,decide_false,Bool.false_eq_true,ite_false,List.sum_cons]
      omega

theorem LossAssignment.shortfallCount_eq_iff {cap quota : Nat}
    {ps : List ((Nat → Prop) × Nat)} {xs : List Nat}
    (h : LossAssignment (cap+1) ps xs)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2)
    (limit : xs.count (cap+1) ≤ quota) (d : Nat) :
    let deficits := List.zipWith (fun p x => min cap p.2 - x) ps xs
    (quota - xs.count (cap+1)) + d * (deficits.filter (fun n => decide (d ≤ n))).length =
      (ps.map (fun p => min cap p.2)).sum + quota - xs.sum ↔
      ∀ n ∈ deficits, n = 0 ∨ n = d := by
  intro deficits
  rw [h.slackIdentity spec limit, Nat.add_left_cancel_iff]
  exact thresholdSharp deficits d

theorem LossAssignment.shortfallTwoLevels {cap quota : Nat}
    {ps : List ((Nat → Prop) × Nat)} {xs : List Nat}
    (h : LossAssignment (cap+1) ps xs)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2)
    (limit : xs.count (cap+1) ≤ quota) (d e : Nat) :
    let deficits := List.zipWith (fun p x => min cap p.2 - x) ps xs
    (quota - xs.count (cap+1)) + d * (deficits.filter (fun n => decide (d ≤ n))).length +
      e * (deficits.filter (fun n => decide (d + e ≤ n))).length ≤
      (ps.map (fun p => min cap p.2)).sum + quota - xs.sum := by
  intro deficits
  rw [h.slackIdentity spec limit]
  have layers (ds : List Nat) :
      d * (ds.filter (fun n => decide (d ≤ n))).length +
      e * (ds.filter (fun n => decide (d + e ≤ n))).length ≤ ds.sum := by
    induction ds with
    | nil => simp
    | cons n ns ih =>
      by_cases hi : d + e ≤ n
      · have lo : d ≤ n := by omega
        simp [hi,lo,Nat.mul_succ]
        omega
      · by_cases lo : d ≤ n <;> simp [hi,lo,Nat.mul_succ] <;> omega
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (layers deficits) _

def layerCharge (ds : List Nat) (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => d * (ds.filter (fun n => decide (base+d ≤ n))).length +
      layerCharge ds (base+d) rest

theorem layerCharge_bound (ds : List Nat) (base : Nat) (steps : List Nat) :
    layerCharge ds base steps ≤ (ds.map (fun n => n-base)).sum := by
  induction steps generalizing base with
  | nil => simp [layerCharge]
  | cons d rest ih =>
    have splitBound (xs : List Nat) :
        d * (xs.filter (fun n => decide (base+d ≤ n))).length +
          (xs.map (fun n => n-(base+d))).sum ≤ (xs.map (fun n => n-base)).sum := by
      induction xs with
      | nil => simp
      | cons n ns tail =>
        by_cases hi : base+d ≤ n <;> simp [hi,Nat.mul_succ] <;> omega
    exact Nat.le_trans (Nat.add_le_add_left (ih (base+d)) _) (splitBound ds)

theorem LossAssignment.shortfallLayers {cap quota : Nat}
    {ps : List ((Nat → Prop) × Nat)} {xs : List Nat}
    (h : LossAssignment (cap+1) ps xs)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2)
    (limit : xs.count (cap+1) ≤ quota) (steps : List Nat) :
    let deficits := List.zipWith (fun p x => min cap p.2 - x) ps xs
    (quota - xs.count (cap+1)) + layerCharge deficits 0 steps ≤
      (ps.map (fun p => min cap p.2)).sum + quota - xs.sum := by
  intro deficits
  rw [h.slackIdentity spec limit]
  apply Nat.add_le_add_left
  simpa using layerCharge_bound deficits 0 steps

theorem unitLayerIdentity (ds : List Nat) (base height : Nat) :
    layerCharge ds base (List.replicate height 1) +
      (ds.map (fun n => n-(base+height))).sum = (ds.map (fun n => n-base)).sum := by
  induction height generalizing base with
  | zero => simp [layerCharge]
  | succ h ih =>
    rw [List.replicate_succ, layerCharge, Nat.add_assoc,
        show base + h.succ = base + 1 + h by omega, ih (base+1)]
    clear ih
    induction ds with
    | nil => simp
    | cons n ns tail =>
      by_cases hi : base+1 ≤ n <;> simp [hi] at tail ⊢ <;> omega

theorem LossAssignment.shortfallExact {cap quota : Nat}
    {ps : List ((Nat → Prop) × Nat)} {xs : List Nat}
    (h : LossAssignment (cap+1) ps xs)
    (spec : ∀ p ∈ ps, ∀ x, p.1 x ↔ x ≤ p.2)
    (limit : xs.count (cap+1) ≤ quota) :
    let deficits := List.zipWith (fun p x => min cap p.2 - x) ps xs
    (quota - xs.count (cap+1)) + layerCharge deficits 0 (List.replicate cap 1) =
      (ps.map (fun p => min cap p.2)).sum + quota - xs.sum := by
  intro deficits
  rw [h.slackIdentity spec limit]
  have vanish (qs : List ((Nat → Prop) × Nat)) (ys : List Nat) :
      ((List.zipWith (fun p x => min cap p.2 - x) qs ys).map (fun n => n-cap)).sum = 0 := by
    induction qs generalizing ys with
    | nil => simp
    | cons p qs ih =>
      cases ys with
      | nil => simp
      | cons x ys =>
        change min cap p.2 - x - cap +
          ((List.zipWith (fun p x => min cap p.2 - x) qs ys).map (fun n => n-cap)).sum = 0
        rw [ih ys]
        omega
  have eq := unitLayerIdentity deficits 0 cap
  have z : (deficits.map (fun n => n-cap)).sum = 0 := vanish ps xs
  simp [z] at eq
  exact congrArg _ eq

theorem layerCharge_append (ds : List Nat) (base : Nat) (a b : List Nat) :
    layerCharge ds base (a ++ b) =
      layerCharge ds base a + layerCharge ds (base+a.sum) b := by
  induction a generalizing base with
  | nil => simp [layerCharge]
  | cons d rest ih =>
    simp only [List.cons_append,List.sum_cons,layerCharge,ih,Nat.add_assoc]

/-- Splitting a layer recovers exactly the contribution of the intermediate band. -/
theorem layerCharge_refine (ds : List Nat) (base d e : Nat) (a b : List Nat) :
    layerCharge ds base (a ++ d :: e :: b) =
      layerCharge ds base (a ++ (d+e) :: b) +
        d * (ds.filter (fun n => decide (base+a.sum+d ≤ n ∧ n < base+a.sum+d+e))).length := by
  have band (xs : List Nat) (k : Nat) :
      (xs.filter (fun n => decide (k ≤ n))).length =
        (xs.filter (fun n => decide (k+e ≤ n))).length +
        (xs.filter (fun n => decide (k ≤ n ∧ n < k+e))).length := by
    induction xs with
    | nil => simp
    | cons n ns ih =>
      by_cases hi : k+e ≤ n
      · have lo : k ≤ n := by omega
        simp [hi,lo,Nat.not_lt.mpr hi,ih]
        omega
      · have lt : n < k+e := by omega
        by_cases lo : k ≤ n <;> simp [hi,lo,lt,ih] <;> omega
  rw [layerCharge_append,layerCharge_append]
  simp only [layerCharge,← Nat.add_assoc]
  rw [band ds (base+a.sum+d), Nat.mul_add,Nat.add_mul]
  omega

def layerFloor (n base : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => (if base+d ≤ n then d else 0) + layerFloor n (base+d) rest

theorem layerCharge_cons (n : Nat) (ds : List Nat) (base : Nat) (steps : List Nat) :
    layerCharge (n :: ds) base steps =
      layerFloor n base steps + layerCharge ds base steps := by
  induction steps generalizing base with
  | nil => simp [layerCharge,layerFloor]
  | cons d rest ih =>
    by_cases hi : base+d ≤ n <;>
      simp [layerCharge,layerFloor,hi,ih,Nat.mul_succ] <;> omega

theorem layerFloor_bound (n base : Nat) (steps : List Nat) :
    layerFloor n base steps ≤ n-base := by
  induction steps generalizing base with
  | nil => simp [layerFloor]
  | cons d rest ih =>
    have h := ih (base+d)
    rw [layerFloor]
    split <;> omega

theorem layerCharge_sharp (ds : List Nat) (base : Nat) (steps : List Nat) :
    layerCharge ds base steps = (ds.map (fun n => n-base)).sum ↔
      ∀ n ∈ ds, layerFloor n base steps = n-base := by
  induction ds with
  | nil =>
    have h := layerCharge_bound [] base steps
    simp at h
    simp [h]
  | cons n ns ih =>
    rw [layerCharge_cons,List.map_cons,List.sum_cons,List.forall_mem_cons,← ih]
    have h := layerFloor_bound n base steps
    have k := layerCharge_bound ns base steps
    omega

theorem layerFloor_exact (n base : Nat) (steps : List Nat) :
    layerFloor n base steps = n-base ↔
      ∃ a b : List Nat, steps = a ++ b ∧ a.sum = n-base := by
  induction steps generalizing base with
  | nil =>
    constructor
    · intro h
      exact ⟨[],[],rfl,h⟩
    · rintro ⟨a,b,e,h⟩
      cases a with
      | nil => exact h
      | cons d ds => cases e
  | cons d rest ih =>
    rw [layerFloor]
    have bound := layerFloor_bound n (base+d) rest
    constructor
    · intro h
      by_cases le : base+d ≤ n
      · simp only [le,ite_true] at h
        obtain ⟨a,b,e,k⟩ := (ih (base+d)).mp (by omega)
        exact ⟨d::a,b,by simp [e],by rw [List.sum_cons]; omega⟩
      · simp only [le,ite_false] at h
        exact ⟨[],d::rest,rfl,by simp; omega⟩
    · rintro ⟨a,b,e,h⟩
      cases a with
      | nil =>
        simp only [List.sum_nil] at h
        split <;> omega
      | cons c cs =>
        simp only [List.cons_append,List.cons.injEq,List.sum_cons] at e h
        obtain ⟨ec,eq⟩ := e
        subst c
        have t := (ih (base+d)).mpr ⟨cs,b,eq,by omega⟩
        split <;> omega

theorem layerCharge_prefix (ds steps : List Nat) :
    layerCharge ds 0 steps = ds.sum ↔
      ∀ n ∈ ds, ∃ a b : List Nat, steps = a ++ b ∧ a.sum = n := by
  have sharp := layerCharge_sharp ds 0 steps
  simp only [layerFloor_exact] at sharp
  simpa using sharp

theorem layerFloor_reached (n base : Nat) (steps : List Nat) :
    ∃ a b : List Nat, steps = a ++ b ∧ a.sum = layerFloor n base steps := by
  induction steps generalizing base with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons d rest ih =>
    have bound := layerFloor_bound n (base+d) rest
    rw [layerFloor]
    split
    · obtain ⟨a,b,e,h⟩ := ih (base+d)
      exact ⟨d::a,b,by simp [e],by simp [h]⟩
    · exact ⟨[],d::rest,rfl,by simp; omega⟩
theorem layerFloor_mono_prefix (n base : Nat) (steps : List Nat) (le : base+steps.sum ≤ n) (tail : List Nat) :
    steps.sum ≤ layerFloor n base (steps ++ tail) := by
  induction steps generalizing base with
  | nil => simp
  | cons d rest ih =>
    rw [List.sum_cons] at le
    have h := ih (base+d) (by omega)
    have hd : base+d ≤ n := by omega
    simp [layerFloor,hd,h]

theorem layerCharge_dominates (coarse fine : List Nat) :
    (∀ ds, layerCharge ds 0 coarse ≤ layerCharge ds 0 fine) ↔
    (∀ a b : List Nat, coarse = a ++ b →
      ∃ c d : List Nat, fine = c ++ d ∧ c.sum = a.sum) := by
  constructor
  · intro dom a b eq
    have hit : layerCharge [a.sum] 0 coarse = [a.sum].sum :=
      (layerCharge_prefix _ _).mpr (by simp only [List.mem_singleton]; rintro n rfl; exact ⟨a,b,eq,rfl⟩)
    have bound := layerCharge_bound [a.sum] 0 fine
    simp at bound
    have h := dom [a.sum]
    have full : layerCharge [a.sum] 0 fine = [a.sum].sum := by rw [hit] at h; simp at h ⊢; omega
    exact (layerCharge_prefix _ _).mp full a.sum (by simp)
  · intro inc ds
    induction ds with
    | nil =>
      have h := layerCharge_bound [] 0 coarse
      simp at h
      simp [h]
    | cons n ns ih =>
      obtain ⟨a,b,e,h⟩ := layerFloor_reached n 0 coarse
      obtain ⟨c,d,rfl,k⟩ := inc a b e
      have bound := layerFloor_bound n 0 coarse
      have lower := layerFloor_mono_prefix n 0 c (by omega) d
      rw [layerCharge_cons,layerCharge_cons]
      omega

/-- Failure of dominance is witnessed by a single deficit no larger
    than the sum of the proposed coarse steps. -/
theorem layerCharge_finite_test (coarse fine : List Nat) :
    (∀ ds, layerCharge ds 0 coarse ≤ layerCharge ds 0 fine) ↔
    (∀ n ≤ coarse.sum, layerCharge [n] 0 coarse ≤ layerCharge [n] 0 fine) := by
  constructor
  · exact fun h n _ => h [n]
  · intro tests
    apply (layerCharge_dominates coarse fine).mpr
    intro a b eq
    have h := tests a.sum (by rw [eq,List.sum_append]; omega)
    have full : layerCharge [a.sum] 0 coarse = [a.sum].sum := by
      apply (layerCharge_prefix _ _).mpr
      simp only [List.mem_singleton]
      rintro n rfl
      exact ⟨a,b,eq,rfl⟩
    have bound := layerCharge_bound [a.sum] 0 fine
    rw [full] at h
    have hit : layerCharge [a.sum] 0 fine = [a.sum].sum := by
      simp at h bound ⊢
      omega
    exact (layerCharge_prefix _ _).mp hit a.sum (by simp)

/-- Enumerate the cumulative thresholds, including the initial level. -/
def layerPrefixes (base : Nat) : List Nat → List Nat
  | [] => [base]
  | x :: xs => base :: layerPrefixes (base+x) xs

theorem mem_layerPrefixes (n base : Nat) (steps : List Nat) :
    n ∈ layerPrefixes base steps ↔
      ∃ a b : List Nat, steps = a ++ b ∧ base+a.sum = n := by
  induction steps generalizing base with
  | nil =>
    constructor
    · intro h
      simp [layerPrefixes] at h
      exact ⟨[],[],rfl,by simp [h]⟩
    · rintro ⟨a,b,e,h⟩
      cases a with
      | nil => simp [layerPrefixes,← h]
      | cons => cases e
  | cons x xs ih =>
    rw [layerPrefixes,List.mem_cons]
    constructor
    · rintro (eq | mem)
      · exact ⟨[],x::xs,rfl,by simp [eq]⟩
      · obtain ⟨a,b,e,h⟩ := (ih (base+x)).mp mem
        exact ⟨x::a,b,by simp [e],by rw [List.sum_cons,← Nat.add_assoc,h]⟩
    · rintro ⟨a,b,e,h⟩
      cases a with
      | nil => exact Or.inl (by simpa using h.symm)
      | cons y ys =>
        simp only [List.cons_append,List.cons.injEq] at e
        obtain ⟨eq,tail⟩ := e
        subst y
        exact Or.inr ((ih (base+x)).mpr ⟨ys,b,tail,by simpa [Nat.add_assoc] using h⟩)

/-- Test only prefix sums, regardless of the sizes of the increments. -/
def prefixTest (coarse fine : List Nat) : Bool :=
  (layerPrefixes 0 coarse).all (fun n => (layerPrefixes 0 fine).contains n)

theorem prefixTest_correct (coarse fine : List Nat) :
    prefixTest coarse fine = true ↔ ∀ ds, layerCharge ds 0 coarse ≤ layerCharge ds 0 fine := by
  rw [layerCharge_dominates]
  simp only [prefixTest,List.all_eq_true,List.contains_iff_mem,mem_layerPrefixes,Nat.zero_add]
  constructor
  · intro h a b eq
    exact h a.sum ⟨a,b,eq,rfl⟩
  · rintro h n ⟨a,b,eq,rfl⟩
    exact h a b eq

/-- A failed test returns a singleton obstruction with its exact charge. -/
def firstMissingLayer (coarse fine : List Nat) : Option Nat :=
  (layerPrefixes 0 coarse).find? (fun n => !(layerPrefixes 0 fine).contains n)

theorem firstMissingLayer_none (coarse fine : List Nat) :
    firstMissingLayer coarse fine = none ↔
      ∀ ds, layerCharge ds 0 coarse ≤ layerCharge ds 0 fine := by
  rw [← prefixTest_correct]
  simp [firstMissingLayer,List.find?_eq_none,prefixTest]

theorem firstMissingLayer_witness {coarse fine : List Nat} {n : Nat}
    (h : firstMissingLayer coarse fine = some n) :
    layerCharge [n] 0 coarse = n ∧ layerCharge [n] 0 fine < n := by
  unfold firstMissingLayer at h
  have present := List.mem_of_find?_eq_some h
  have absent := List.find?_some h
  have exactAt (steps : List Nat) :
      layerCharge [n] 0 steps = n ↔ n ∈ layerPrefixes 0 steps := by
    rw [mem_layerPrefixes]
    simpa using layerCharge_prefix [n] steps
  have bound := layerCharge_bound [n] 0 fine
  simp at bound absent
  have ne := mt (exactAt fine).mp absent
  exact ⟨(exactAt coarse).mpr present,by omega⟩

/-- Every smaller coarse threshold survives in the fine list. -/
theorem firstMissingLayer_minimal {coarse fine : List Nat} {n : Nat}
    (h : firstMissingLayer coarse fine = some n) :
    ∀ m ∈ layerPrefixes 0 coarse, m < n → m ∈ layerPrefixes 0 fine := by
  let bad := fun k => !(layerPrefixes 0 fine).contains k
  have aux (steps : List Nat) (base : Nat)
      (found : (layerPrefixes base steps).find? bad = some n) :
      ∀ m ∈ layerPrefixes base steps, m < n → m ∈ layerPrefixes 0 fine := by
    induction steps generalizing base with
    | nil =>
      rw [layerPrefixes,List.find?_cons] at found
      intro m hm lt
      simp [layerPrefixes] at hm
      split at found
      · have eq := Option.some.inj found
        omega
      · cases found
    | cons x xs ih =>
      rw [layerPrefixes,List.find?_cons] at found
      intro m hm lt
      rw [layerPrefixes,List.mem_cons] at hm
      split at found
      · have eq : base = n := Option.some.inj found
        rcases hm with rfl | mem
        · omega
        obtain ⟨a,b,_,e⟩ := (mem_layerPrefixes _ _ _).mp mem
        omega
      · rename_i good
        rcases hm with eq | mem
        · subst m
          simpa [bad] using good
        exact ih _ found m mem lt
  exact aux coarse 0 h

/-- The first missing prefix minimizes total mass among all counterexamples. -/
theorem firstMissingLayer_le_sum {coarse fine : List Nat} {n : Nat}
    (h : firstMissingLayer coarse fine = some n) (ds : List Nat)
    (fails : layerCharge ds 0 fine < layerCharge ds 0 coarse) : n ≤ ds.sum := by
  induction ds with
  | nil =>
    have b := layerCharge_bound [] 0 coarse
    simp at b
    omega
  | cons x xs ih =>
    rw [layerCharge_cons,layerCharge_cons] at fails
    rw [List.sum_cons]
    by_cases small : x < n
    · obtain ⟨a,b,e,k⟩ := layerFloor_reached x 0 coarse
      have bound := layerFloor_bound x 0 coarse
      have mem : a.sum ∈ layerPrefixes 0 coarse :=
        (mem_layerPrefixes _ _ _).mpr ⟨a,b,e,by simp⟩
      obtain ⟨c,d,eq,sum⟩ := (mem_layerPrefixes _ _ _).mp
        (firstMissingLayer_minimal h a.sum mem (by omega))
      have lower := layerFloor_mono_prefix x 0 c (by omega) d
      rw [← eq] at lower
      have tail := ih (by omega)
      omega
    · omega

/-- At minimum mass every obstruction consists of one pile and zeros. -/
theorem firstMissingLayer_shape {coarse fine : List Nat} {n : Nat}
    (h : firstMissingLayer coarse fine = some n) (ds : List Nat)
    (mass : ds.sum = n) :
    layerCharge ds 0 fine < layerCharge ds 0 coarse ↔
      ds.filter (fun x => decide (0 < x)) = [n] := by
  have witness := firstMissingLayer_witness h
  have pos : 0 < n := by omega
  have zeros (xs : List Nat) (z : xs.sum = 0) :
      xs.filter (fun x => decide (0 < x)) = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.sum_cons] at z
      simp [show x = 0 by omega,ih (by omega)]
  have zeroCharge (xs steps : List Nat) (z : xs.sum = 0) :
      layerCharge xs 0 steps = 0 := by
    have bound := layerCharge_bound xs 0 steps
    simp [z] at bound
    exact bound
  induction ds with
  | nil => simp at mass; omega
  | cons x xs ih =>
    rw [List.sum_cons] at mass
    rw [layerCharge_cons,layerCharge_cons]
    by_cases eq : x = 0
    · have a := layerFloor_bound x 0 fine
      have b := layerFloor_bound x 0 coarse
      have t := ih (by omega)
      rw [show layerFloor x 0 fine = 0 by omega,show layerFloor x 0 coarse = 0 by omega]
      simpa [eq] using t
    have xp : 0 < x := by omega
    simp only [List.filter_cons,xp,decide_true,ite_true,List.cons.injEq]
    by_cases full : x = n
    · have z : xs.sum = 0 := by omega
      rw [zeros xs z,zeroCharge xs fine z,zeroCharge xs coarse z,full]
      have a := zeroCharge [] fine rfl
      have b := zeroCharge [] coarse rfl
      simp only [layerCharge_cons,a,b,Nat.add_zero] at witness
      simp [witness]
    · have fx : layerFloor x 0 coarse ≤ layerFloor x 0 fine := by
        have a := zeroCharge [] fine rfl
        have b := zeroCharge [] coarse rfl
        apply Nat.le_of_not_gt
        intro bad
        have m := firstMissingLayer_le_sum h [x] (by simp [layerCharge_cons,a,b,bad])
        simp at m
        omega
      have tail : layerCharge xs 0 coarse ≤ layerCharge xs 0 fine := by
        apply Nat.le_of_not_gt
        intro bad
        have m := firstMissingLayer_le_sum h xs bad
        omega
      omega


theorem layerCharge_singleton_obstruction (ds coarse fine : List Nat)
    (fails : layerCharge ds 0 fine < layerCharge ds 0 coarse) :
    ∃ x ∈ ds, layerCharge [x] 0 fine < layerCharge [x] 0 coarse := by
  have zero (l : List Nat) : layerCharge [] 0 l = 0 := by
    simpa using layerCharge_bound [] 0 l
  induction ds with
  | nil => simp [zero] at fails
  | cons x xs ih =>
    rw [layerCharge_cons, layerCharge_cons] at fails
    by_cases bad : layerFloor x 0 fine < layerFloor x 0 coarse
    · exact ⟨x, by simp, by simp [layerCharge_cons, zero, bad]⟩
    obtain ⟨y, mem, hy⟩ := ih (by omega)
    exact ⟨y, List.mem_cons_of_mem _ mem, hy⟩

theorem boundedPileDominance {coarse fine : List Nat} {n : Nat}
    (h : firstMissingLayer coarse fine = some n) (cap : Nat) :
    (∀ ds : List Nat, (∀ x ∈ ds, x ≤ cap) →
      layerCharge ds 0 coarse ≤ layerCharge ds 0 fine) ↔ cap < n := by
  constructor
  · intro dom
    apply Nat.lt_of_not_ge
    intro ge
    have t := dom [n] (by simpa using ge)
    have w := firstMissingLayer_witness h
    omega
  · intro small ds bounded
    apply Nat.le_of_not_gt
    intro fails
    obtain ⟨x, mem, bad⟩ := layerCharge_singleton_obstruction ds coarse fine fails
    have lower := firstMissingLayer_le_sum h [x] bad
    simp at lower
    exact (Nat.not_le_of_gt small) (Nat.le_trans lower (bounded x mem))

/-- A uniform loss per pile is controlled exactly by distances from
    coarse prefix sums to the preceding fine prefix sums. -/
theorem layerCharge_loss_iff (coarse fine : List Nat) (loss : Nat) :
    (∀ ds : List Nat, layerCharge ds 0 coarse ≤
      layerCharge ds 0 fine + ds.length * loss) ↔
    (∀ a b : List Nat, coarse = a ++ b →
      ∃ c d : List Nat, fine = c ++ d ∧ c.sum ≤ a.sum ∧ a.sum ≤ c.sum + loss) := by
  constructor
  · intro dom a b eq
    obtain ⟨c,d,e,h⟩ := layerFloor_reached a.sum 0 fine
    have upper := layerFloor_bound a.sum 0 fine
    have lower := layerFloor_mono_prefix a.sum 0 a (by simp) b
    rw [← eq] at lower
    have zero (l : List Nat) : layerCharge [] 0 l = 0 := by
      simpa using layerCharge_bound [] 0 l
    have t := dom [a.sum]
    simp only [layerCharge_cons, zero, List.length_singleton, Nat.one_mul] at t
    exact ⟨c,d,e,by omega,by omega⟩
  · intro approx ds
    induction ds with
    | nil =>
      have t := layerCharge_bound [] 0 coarse
      simp at t
      simp [t]
    | cons x xs ih =>
      obtain ⟨a,b,e,h⟩ := layerFloor_reached x 0 coarse
      obtain ⟨c,d,rfl,le,dist⟩ := approx a b e
      have bound := layerFloor_bound x 0 coarse
      have lower := layerFloor_mono_prefix x 0 c (by omega) d
      rw [layerCharge_cons, layerCharge_cons, List.length_cons, Nat.succ_mul]
      omega

/-- Scan all coarse prefix sums to compute the least uniform loss. -/
def prefixLoss (coarse fine : List Nat) : Nat :=
  (layerPrefixes 0 coarse).foldr (fun n acc => max (n - layerFloor n 0 fine) acc) 0

theorem prefixLoss_le (coarse fine : List Nat) (loss : Nat) :
    prefixLoss coarse fine ≤ loss ↔
      ∀ ds : List Nat, layerCharge ds 0 coarse ≤ layerCharge ds 0 fine + ds.length * loss := by
  have scan (xs : List Nat) :
      xs.foldr (fun n acc => max (n - layerFloor n 0 fine) acc) 0 ≤ loss ↔
        ∀ n ∈ xs, n ≤ layerFloor n 0 fine + loss := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldr_cons, Nat.max_le, ih, List.forall_mem_cons]
      exact and_congr (by omega) Iff.rfl
  rw [prefixLoss, scan, layerCharge_loss_iff]
  constructor
  · intro bound a b eq
    have h := bound a.sum ((mem_layerPrefixes _ _ _).mpr ⟨a,b,eq,by simp⟩)
    obtain ⟨c,d,e,k⟩ := layerFloor_reached a.sum 0 fine
    have t := layerFloor_bound a.sum 0 fine
    exact ⟨c,d,e,by omega,by omega⟩
  · intro approx n mem
    obtain ⟨a,b,eq,h⟩ := (mem_layerPrefixes _ _ _).mp mem
    obtain ⟨c,d,rfl,le,k⟩ := approx a b eq
    have t := layerFloor_mono_prefix n 0 c (by omega) d
    omega

theorem prefixLoss_triangle (a b c : List Nat) :
    prefixLoss a c ≤ prefixLoss a b + prefixLoss b c := by
  apply (prefixLoss_le _ _ _).mpr
  intro ds
  have h := (prefixLoss_le a b _).mp (Nat.le_refl _) ds
  have k := (prefixLoss_le b c _).mp (Nat.le_refl _) ds
  rw [Nat.mul_add]
  omega

/-- An additive allowance independent of pile count cannot rescue
    a failed comparison. Repeat the same distribution to amplify it. -/
theorem uniformSlack_iff (a b : List Nat) (slack : Nat) :
    (∀ ds, layerCharge ds 0 a ≤ layerCharge ds 0 b + slack) ↔
      prefixLoss a b = 0 := by
  have zero (l : List Nat) : layerCharge [] 0 l = 0 := by
    simpa using layerCharge_bound [] 0 l
  have copies (n x : Nat) (l : List Nat) :
      layerCharge (List.replicate n x) 0 l = n * layerFloor x 0 l := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [List.replicate_succ, layerCharge_cons, ih, Nat.succ_mul, Nat.add_comm]
  constructor
  · intro bound
    apply Nat.eq_zero_of_le_zero
    apply (prefixLoss_le _ _ _).mpr
    intro ds
    simp only [Nat.mul_zero, Nat.add_zero]
    apply Nat.le_of_not_gt
    intro fails
    obtain ⟨x,_,bad⟩ := layerCharge_singleton_obstruction ds a b fails
    simp only [layerCharge_cons, zero, Nat.add_zero] at bad
    have h := bound (List.replicate (slack+1) x)
    rw [copies,copies] at h
    have gap := Nat.mul_le_mul_left (slack+1) (Nat.succ_le_of_lt bad)
    rw [Nat.mul_succ] at gap
    omega
  · intro eq ds
    have t := (prefixLoss_le a b _).mp (Nat.le_refl _) ds
    rw [eq,Nat.mul_zero] at t
    omega

/-- Exact worst loss at each fixed pile count, attained on equal piles. -/
theorem fixedCountLoss (a b : List Nat) (n slack : Nat) :
    (∀ ds : List Nat, ds.length = n →
      layerCharge ds 0 a ≤ layerCharge ds 0 b + slack) ↔
      n * prefixLoss a b ≤ slack := by
  have zero (l : List Nat) : layerCharge [] 0 l = 0 := by
    simpa using layerCharge_bound [] 0 l
  have copies (n x : Nat) (l : List Nat) :
      layerCharge (List.replicate n x) 0 l = n * layerFloor x 0 l := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [List.replicate_succ, layerCharge_cons, ih, Nat.succ_mul, Nat.add_comm]
  constructor
  · intro bound
    by_cases z : prefixLoss a b = 0
    · simp [z]
    have witness : ∃ x, layerFloor x 0 b + (prefixLoss a b - 1) < layerFloor x 0 a := by
      apply Classical.byContradiction
      intro none
      have le := (prefixLoss_le a b (prefixLoss a b - 1)).mpr (by
        intro ds
        induction ds with
        | nil => simp [zero]
        | cons x xs ih =>
          have t := Nat.le_of_not_gt (fun h => none ⟨x,h⟩)
          rw [layerCharge_cons,layerCharge_cons,List.length_cons,Nat.succ_mul]
          omega)
      omega
    obtain ⟨x,hx⟩ := witness
    have t := bound (List.replicate n x) (by simp)
    rw [copies,copies] at t
    have le := Nat.mul_le_mul_left n (show layerFloor x 0 b + prefixLoss a b ≤
        layerFloor x 0 a by omega)
    rw [Nat.mul_add] at le
    omega
  · intro le ds len
    have t := (prefixLoss_le a b _).mp (Nat.le_refl _) ds
    rw [len] at t
    omega

/-- Exact criterion for an affine loss budget, simultaneously for all
    distributions with at most n piles. -/
theorem affineCountLoss (a b : List Nat) (n rate slack : Nat) :
    (∀ ds : List Nat, ds.length ≤ n →
      layerCharge ds 0 a ≤ layerCharge ds 0 b + ds.length * rate + slack) ↔
      n * (prefixLoss a b - rate) ≤ slack := by
  rw [Nat.mul_sub]
  constructor
  · intro h
    have t := (fixedCountLoss a b n (n * rate + slack)).mp (by
      intro ds len
      have k := h ds (Nat.le_of_eq len)
      rw [len] at k
      omega)
    omega
  · intro bound ds len
    have h := Nat.mul_le_mul_right (prefixLoss a b - rate) len
    rw [Nat.mul_sub, Nat.mul_sub] at h
    have t := (prefixLoss_le a b _).mp (Nat.le_refl _) ds
    omega

theorem affineUniformLoss (a b : List Nat) (rate slack : Nat) :
    (∀ ds : List Nat, layerCharge ds 0 a ≤
      layerCharge ds 0 b + ds.length * rate + slack) ↔ prefixLoss a b ≤ rate := by
  constructor
  · intro h
    have t := (affineCountLoss a b (slack+1) rate slack).mp (fun ds _ => h ds)
    apply Nat.le_of_not_gt
    intro bad
    have k := Nat.mul_le_mul_left (slack+1) (show 1 ≤ prefixLoss a b - rate by omega)
    rw [Nat.mul_one] at k
    omega
  · intro le ds
    have t := (prefixLoss_le a b rate).mp le ds
    omega

/-- The extremal penalty can be charged only to nonempty piles. -/
theorem supportLoss (a b : List Nat) (n slack : Nat) :
    (∀ ds : List Nat, (ds.filter (fun x => decide (0 < x))).length ≤ n →
      layerCharge ds 0 a ≤ layerCharge ds 0 b + slack) ↔
      n * prefixLoss a b ≤ slack := by
  have drop (ds l : List Nat) : layerCharge (ds.filter (fun x => decide (0 < x))) 0 l =
      layerCharge ds 0 l := by
    induction ds with
    | nil => rfl
    | cons x xs ih =>
      by_cases pos : 0 < x
      · simp [pos,layerCharge_cons,ih]
      · have t := layerFloor_bound x 0 l
        have z : layerFloor x 0 l = 0 := by omega
        simp [pos,layerCharge_cons,ih,z]
  constructor
  · intro h
    apply (fixedCountLoss a b n slack).mp
    intro ds len
    exact h ds (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq len))
  · intro bound ds len
    have h := (fixedCountLoss a b _ slack).mpr
      (Nat.le_trans (Nat.mul_le_mul_right _ len) bound)
      (ds.filter (fun x => decide (0 < x))) rfl
    rw [drop,drop] at h
    exact h

/-- At a fixed denominator, a mixed charge allowance can be tested
    on prefixes. A constant global slack disappears by replication. -/
theorem mixedLoss (a b : List Nat) (scale rate fee slack : Nat) :
    (∀ ds : List Nat, scale * layerCharge ds 0 a ≤
      scale * layerCharge ds 0 b + rate * ds.sum + fee * ds.length + slack) ↔
    ∀ x ∈ layerPrefixes 0 a, scale * x ≤ scale * layerFloor x 0 b + rate * x + fee := by
  have zero (l : List Nat) : layerCharge [] 0 l = 0 := by
    simpa using layerCharge_bound [] 0 l
  constructor
  · intro bound x mem
    obtain ⟨c,d,rfl,h⟩ := (mem_layerPrefixes _ _ _).mp mem
    have t := layerFloor_mono_prefix x 0 c (by omega) d
    have full : layerFloor x 0 (c ++ d) = x := by
      have u := layerFloor_bound x 0 (c ++ d)
      omega
    have copies (n : Nat) (l : List Nat) :
        layerCharge (List.replicate n x) 0 l = n * layerFloor x 0 l := by
      induction n with
      | zero => simp [zero]
      | succ n ih =>
        rw [List.replicate_succ,layerCharge_cons,ih,Nat.succ_mul,Nat.add_comm]
    have mass (n : Nat) : (List.replicate n x).sum = n * x := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
    have k := bound (List.replicate (slack+1) x)
    rw [copies,copies,full,mass,List.length_replicate,Nat.mul_comm fee (slack+1),Nat.mul_left_comm scale (slack+1),
      Nat.mul_left_comm scale (slack+1),Nat.mul_left_comm rate (slack+1)] at k
    apply Nat.le_of_not_gt
    intro bad
    have gap := Nat.mul_le_mul_left (slack+1) (Nat.succ_le_of_lt bad)
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add] at gap
    omega
  · intro test ds
    induction ds with
    | nil => simp [zero]
    | cons x xs ih =>
      obtain ⟨c,d,e,h⟩ := layerFloor_reached x 0 a
      have bound := layerFloor_bound x 0 a
      have le : c.sum ≤ x := by omega
      have k := test c.sum ((mem_layerPrefixes _ _ _).mpr ⟨c,d,e,by simp⟩)
      obtain ⟨f,g,rfl,eq⟩ := layerFloor_reached c.sum 0 b
      have ub := layerFloor_bound c.sum 0 (f ++ g)
      have lower := layerFloor_mono_prefix x 0 f (by omega) g
      have m := Nat.mul_le_mul_left scale (show layerFloor c.sum 0 (f ++ g) ≤
        layerFloor x 0 (f ++ g) by omega)
      have r := Nat.mul_le_mul_left rate le
      rw [layerCharge_cons,layerCharge_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.mul_add,Nat.mul_add,← h]
      omega

/-- To verify a proportional loss, it suffices to test coarse
    prefix sums, even with a fixed allowance for the whole list. -/
theorem massLoss (a b : List Nat) (scale rate slack : Nat) :
    (∀ ds : List Nat, scale * layerCharge ds 0 a ≤
      scale * layerCharge ds 0 b + rate * ds.sum + slack) ↔
    ∀ x ∈ layerPrefixes 0 a, scale * x ≤ scale * layerFloor x 0 b + rate * x := by
  simpa only [Nat.zero_mul, Nat.add_zero] using mixedLoss a b scale rate 0 slack

/-- Least integer rate for the chosen denominator, independent of slack. -/
def massRate (a b : List Nat) (scale : Nat) : Nat :=
  (layerPrefixes 0 a).foldr (fun x acc =>
    max ((scale * (x - layerFloor x 0 b) + (x - 1)) / x) acc) 0

theorem massRate_le (a b : List Nat) (scale rate slack : Nat) :
    massRate a b scale ≤ rate ↔
      ∀ ds : List Nat, scale * layerCharge ds 0 a ≤
        scale * layerCharge ds 0 b + rate * ds.sum + slack := by
  have one (x : Nat) :
      (scale * (x - layerFloor x 0 b) + (x - 1)) / x ≤ rate ↔
      scale * x ≤ scale * layerFloor x 0 b + rate * x := by
    by_cases z : x = 0
    · simp [z]
    rw [Nat.div_le_iff_le_mul (show 0 < x by omega), Nat.mul_sub]
    omega
  rw [massLoss,massRate]
  generalize layerPrefixes 0 a = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.max_le,List.forall_mem_cons]
    exact and_congr (one x) ih

theorem massRate_compose (a b c : List Nat) (s t : Nat) :
    massRate a c (s*t) ≤ massRate a b s * t + (s - massRate a b s) * massRate b c t := by
  let r := massRate a b s
  let q := massRate b c t
  have cap (l k : List Nat) (n : Nat) : massRate l k n ≤ n := by
    apply (massRate_le l k n n 0).mpr
    intro ds
    have h := Nat.mul_le_mul_left n (layerCharge_bound ds 0 l)
    simp at h
    omega
  have rs : r ≤ s := cap a b s
  have qt : q ≤ t := cap b c t
  apply (massRate_le a c _ _ 0).mpr
  apply (massLoss a c _ _ 0).mpr
  intro x mem
  have ab := (massLoss a b s r 0).mp ((massRate_le a b s r 0).mp (Nat.le_refl _)) x mem
  obtain ⟨l,k,e,h⟩ := layerFloor_reached x 0 b
  have bc := (massLoss b c t q 0).mp ((massRate_le b c t q 0).mp (Nat.le_refl _))
    l.sum ((mem_layerPrefixes _ _ _).mpr ⟨l,k,e,by simp⟩)
  have bound := layerFloor_bound x 0 b
  obtain ⟨u,v,rfl,eq⟩ := layerFloor_reached l.sum 0 c
  have ub := layerFloor_bound l.sum 0 (u ++ v)
  have mono := layerFloor_mono_prefix x 0 u (by omega) v
  have first : (s-r)*x ≤ s*l.sum := by rw [Nat.sub_mul,h]; omega
  have second : (t-q)*l.sum ≤ t*layerFloor x 0 (u ++ v) := by
    rw [Nat.sub_mul]
    have m := Nat.mul_le_mul_left t (show layerFloor l.sum 0 (u ++ v) ≤
      layerFloor x 0 (u ++ v) by omega)
    omega
  have lo := Nat.mul_le_mul_left (t-q) first
  rw [Nat.mul_left_comm (t-q) s] at lo
  have hi := Nat.mul_le_mul_left s second
  have both := Nat.le_trans lo hi
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (t-q)] at both
  have split : (s-r)*(t-q) + (r*t + (s-r)*q) = s*t := by
    rw [Nat.add_comm (r*t), ← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel qt,
        ← Nat.add_mul, Nat.sub_add_cancel rs]
  have id := congrArg (fun n => n*x) split
  change ((s-r)*(t-q) + (r*t + (s-r)*q))*x = s*t*x at id
  rw [Nat.add_mul] at id
  change s*t*x ≤ s*t*layerFloor x 0 (u ++ v) + (r*t + (s-r)*q)*x
  omega

/-- Minimum per-pile fee at any prescribed mass rate. -/
def mixedFee (a b : List Nat) (scale rate : Nat) : Nat :=
  (layerPrefixes 0 a).foldr (fun x acc =>
    max (scale * x - (scale * layerFloor x 0 b + rate * x)) acc) 0

theorem mixedFee_le (a b : List Nat) (scale rate fee slack : Nat) :
    mixedFee a b scale rate ≤ fee ↔
      ∀ ds : List Nat, scale * layerCharge ds 0 a ≤
        scale * layerCharge ds 0 b + rate * ds.sum + fee * ds.length + slack := by
  rw [mixedLoss,mixedFee]
  generalize layerPrefixes 0 a = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.max_le,List.forall_mem_cons]
    exact and_congr (by omega) ih

/-- Discrete convexity of the optimal fee as the mass rate varies. -/
theorem mixedFee_convex (a b : List Nat) (scale rate : Nat) :
    2 * mixedFee a b scale (rate+1) ≤
      mixedFee a b scale rate + mixedFee a b scale (rate+2) := by
  have test (r : Nat) := (mixedLoss a b scale r _ 0).mp
    ((mixedFee_le a b scale r _ 0).mp (Nat.le_refl _))
  let total := mixedFee a b scale rate + mixedFee a b scale (rate+2)
  suffices mixedFee a b scale (rate+1) ≤ total / 2 by unfold total at *; omega
  apply (mixedFee_le a b scale (rate+1) _ 0).mpr
  apply (mixedLoss a b scale (rate+1) _ 0).mpr
  intro x mem
  have l := test rate x mem
  have r := test (rate+2) x mem
  rw [Nat.add_mul,Nat.two_mul] at r
  rw [Nat.succ_mul]
  unfold total
  omega

/-- A local minimum of the combined fee and mass cost is global. -/
theorem mixedCost_minimum (a b : List Nat) (scale piles mass : Nat) :
    let cost := fun r => mass * r + piles * mixedFee a b scale r
    ∀ r, cost r ≤ cost (r-1) → cost r ≤ cost (r+1) → ∀ k, cost r ≤ cost k := by
  intro cost r left right
  have convex (i : Nat) : 2 * cost (i+1) ≤ cost i + cost (i+2) := by
    have t := Nat.mul_le_mul_left piles (mixedFee_convex a b scale i)
    rw [Nat.mul_add,Nat.mul_left_comm piles 2] at t
    unfold cost
    rw [Nat.mul_succ mass, Nat.mul_succ mass (i+1), Nat.mul_succ mass i]
    omega
  have up (i n : Nat) (h : cost i ≤ cost (i+1)) : cost i ≤ cost (i+n) := by
    induction n generalizing i with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have t := convex i
      have step : cost (i+1) ≤ cost (i+2) := by omega
      rw [show i+n.succ = i+1+n by omega]
      exact Nat.le_trans h (ih (i+1) step)
  have down (i n : Nat) (h : cost i ≤ cost (i-1)) : cost i ≤ cost (i-n) := by
    induction n generalizing i with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have step : cost (i-1) ≤ cost (i-1-1) := by
        cases i with
        | zero => exact Nat.le_refl _
        | succ j =>
          cases j with
          | zero => exact Nat.le_refl _
          | succ k =>
            change cost (k+1) ≤ cost k
            change cost (k+2) ≤ cost (k+1) at h
            have t := convex k
            omega
      rw [show i-n.succ = i-1-n by omega]
      exact Nat.le_trans h (ih _ step)
  intro k
  by_cases h : r ≤ k
  · simpa [Nat.add_sub_of_le h] using up r (k-r) right
  · have t := down r (r-k) left
    rw [show r-(r-k) = k by omega] at t
    exact t

/-- A finite search suffices because rate = scale already gives zero fee. -/
def bestMixedRate (a b : List Nat) (scale piles mass : Nat) : Nat :=
  let cost := fun r => mass*r + piles*mixedFee a b scale r
  (List.range (scale+1)).foldl (fun i j => if cost j < cost i then j else i) 0

theorem bestMixedRate_optimal (a b : List Nat) (scale piles mass : Nat) :
    let cost := fun r => mass*r + piles*mixedFee a b scale r
    ∀ r, cost (bestMixedRate a b scale piles mass) ≤ cost r := by
  intro cost r
  let step := fun i j => if cost j < cost i then j else i
  have scan (xs : List Nat) (i : Nat) :
      cost (xs.foldl step i) ≤ cost i ∧
      ∀ j ∈ xs, cost (xs.foldl step i) ≤ cost j := by
    induction xs generalizing i with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨h,k⟩ := ih (step i x)
      rw [List.foldl_cons,List.forall_mem_cons]
      refine ⟨?_,?_,k⟩
      · apply Nat.le_trans h
        unfold step
        split <;> omega
      · apply Nat.le_trans h
        unfold step
        split <;> omega
  have small (j : Nat) (hj : j ≤ scale) :
      cost (bestMixedRate a b scale piles mass) ≤ cost j :=
    (scan (List.range (scale+1)) 0).2 j (List.mem_range.mpr (by omega))
  by_cases h : r ≤ scale
  · exact small r h
  have z : mixedFee a b scale scale ≤ 0 := by
    apply (mixedFee_le a b scale scale 0 0).mpr
    intro ds
    have k := layerCharge_bound ds 0 a
    simp at k
    have t := Nat.mul_le_mul_left scale k
    omega
  apply Nat.le_trans (small scale (Nat.le_refl _))
  have t := Nat.mul_le_mul_left mass (Nat.le_of_not_ge h)
  unfold cost
  rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
  omega

/-- Optimize over all global affine comparisons, then apply the
    resulting bound to distributions with both mass and support caps. -/
def mixedBudget (a b : List Nat) (scale piles mass : Nat) : Nat :=
  let r := bestMixedRate a b scale piles mass
  mass*r + piles*mixedFee a b scale r

theorem mixedBudget_bound (a b : List Nat) (scale piles mass : Nat)
    (ds : List Nat) (cap : ds.sum ≤ mass)
    (support : (ds.filter (fun x => decide (0 < x))).length ≤ piles) :
    scale * layerCharge ds 0 a ≤ scale * layerCharge ds 0 b +
      mixedBudget a b scale piles mass := by
  let r := bestMixedRate a b scale piles mass
  let f := mixedFee a b scale r
  let xs := ds.filter (fun x => decide (0 < x))
  have drop (l : List Nat) : layerCharge xs 0 l = layerCharge ds 0 l := by
    clear cap support
    unfold xs
    induction ds with
    | nil => rfl
    | cons x ys ih =>
      by_cases pos : 0 < x
      · simp [pos,layerCharge_cons,ih]
      · have t := layerFloor_bound x 0 l
        have z : layerFloor x 0 l = 0 := by omega
        simp [pos,layerCharge_cons,ih,z]
  have small (ys : List Nat) : (ys.filter (fun x => decide (0 < x))).sum ≤ ys.sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      by_cases pos : 0 < x
      · simpa [pos] using ih
      · simp [show x = 0 by omega,ih]
  have t := (mixedFee_le a b scale r f 0).mp (Nat.le_refl _) xs
  rw [drop,drop,Nat.mul_comm r,Nat.mul_comm f] at t
  have m := Nat.mul_le_mul_right r (show xs.sum ≤ mass from Nat.le_trans (small ds) cap)
  have p := Nat.mul_le_mul_right f (show xs.length ≤ piles from support)
  change _ ≤ _ + (mass*r + piles*f)
  omega

/-- No globally valid affine comparison, even with fixed slack,
    can lower the optimized budget at the prescribed caps. -/
theorem mixedBudget_optimal (a b : List Nat) (scale piles mass rate fee slack : Nat)
    (valid : ∀ ds : List Nat, scale * layerCharge ds 0 a ≤
      scale * layerCharge ds 0 b + rate * ds.sum + fee * ds.length + slack) :
    mixedBudget a b scale piles mass ≤ mass * rate + piles * fee + slack := by
  have le := (mixedFee_le a b scale rate fee slack).mpr valid
  have opt := bestMixedRate_optimal a b scale piles mass rate
  apply Nat.le_trans opt
  have t := Nat.mul_le_mul_left piles le
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl (mass * rate)) t) (Nat.le_add_right _ _)

/-- Equality in a valid affine charge bound holds exactly on contact piles. -/
theorem mixedCharge_eq_iff (a b ds : List Nat) (scale rate fee : Nat)
    (valid : mixedFee a b scale rate ≤ fee) :
    scale * layerCharge ds 0 a = scale * layerCharge ds 0 b + ds.sum*rate + ds.length*fee ↔
      ∀ x ∈ ds, scale * layerFloor x 0 a = scale * layerFloor x 0 b + rate*x + fee := by
  have bound := (mixedFee_le a b scale rate fee 0).mp valid
  have empty (l : List Nat) : layerCharge [] 0 l = 0 := by
    have h := layerCharge_bound [] 0 l
    simpa using h
  induction ds with
  | nil => simp [empty]
  | cons x xs ih =>
    have hx := bound [x]
    simp [layerCharge_cons, empty, Nat.mul_comm rate x] at hx
    have ht := bound xs
    rw [Nat.mul_comm rate xs.sum, Nat.mul_comm fee xs.length] at ht
    rw [List.forall_mem_cons, ih.symm, layerCharge_cons, layerCharge_cons,
      Nat.mul_add, Nat.mul_add, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.succ_mul, Nat.mul_comm rate x]
    omega

/-- Any mixture of tight pile sizes certifies the optimized budget. -/
theorem mixedBudget_contacts (a b ds : List Nat) (scale rate fee : Nat)
    (valid : mixedFee a b scale rate ≤ fee)
    (tight : ∀ x ∈ ds, scale * layerFloor x 0 a =
      scale * layerFloor x 0 b + rate*x + fee) :
    mixedBudget a b scale ds.length ds.sum = ds.sum*rate + ds.length*fee := by
  have ub := mixedBudget_optimal a b scale ds.length ds.sum rate fee 0
    ((mixedFee_le a b scale rate fee 0).mp valid)
  have lb := mixedBudget_bound a b scale ds.length ds.sum ds
    (Nat.le_refl _) (List.length_filter_le _ _)
  have eq := (mixedCharge_eq_iff a b ds scale rate fee valid).mpr tight
  omega

/-- A distribution of identical piles saturating the rate and fee
    certificate proves sharpness even against non-affine bounds. -/
theorem mixedBudget_sharp (a b : List Nat) (scale piles x rate fee : Nat)
    (valid : mixedFee a b scale rate ≤ fee)
    (tight : scale * layerFloor x 0 a =
      scale * layerFloor x 0 b + rate*x + fee) :
    mixedBudget a b scale piles (piles*x) = piles*x*rate + piles*fee := by
  have h := mixedBudget_contacts a b (List.replicate piles x) scale rate fee valid
    (fun y hy => by rw [(List.mem_replicate.mp hy).2]; exact tight)
  have mass (n : Nat) : (List.replicate n x).sum = n*x := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
  simpa [mass] using h

/-- Splitting the caps cannot increase the sum of optimized budgets.
Equality requires a common minimizing rate, even if the individual
tie-breaking choices of bestMixedRate differ. -/
theorem mixedBudget_split (a b : List Nat) (scale p q m n : Nat) :
    let cost := fun i j r => j*r + i*mixedFee a b scale r
    let total := mixedBudget a b scale (p+q) (m+n)
    let separate := mixedBudget a b scale p m + mixedBudget a b scale q n
    separate ≤ total ∧ (separate = total ↔
      ∃ r, mixedBudget a b scale p m = cost p m r ∧
           mixedBudget a b scale q n = cost q n r) := by
  intro cost total separate
  let r := bestMixedRate a b scale (p+q) (m+n)
  have left : mixedBudget a b scale p m ≤ cost p m r :=
    bestMixedRate_optimal a b scale p m r
  have right : mixedBudget a b scale q n ≤ cost q n r :=
    bestMixedRate_optimal a b scale q n r
  have split (t : Nat) : cost (p+q) (m+n) t = cost p m t + cost q n t := by
    unfold cost
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have eq : total = cost p m r + cost q n r := split r
  unfold separate
  refine ⟨by omega, fun h => ⟨r, by omega, by omega⟩, ?_⟩
  rintro ⟨t, ht, hu⟩
  have opt : total ≤ cost (p+q) (m+n) t := bestMixedRate_optimal a b scale (p+q) (m+n) t
  rw [split] at opt
  omega

/-- Scaling both caps preserves the optimal cost per copy. -/
theorem mixedBudget_scaleCaps (a b : List Nat) (scale p m k : Nat) :
    mixedBudget a b scale (k*p) (k*m) = k * mixedBudget a b scale p m := by
  let r := bestMixedRate a b scale p m
  let t := bestMixedRate a b scale (k*p) (k*m)
  have le : mixedBudget a b scale (k*p) (k*m) ≤
      k*m*r + k*p*mixedFee a b scale r := bestMixedRate_optimal a b scale (k*p) (k*m) r
  have ge := Nat.mul_le_mul_left k (bestMixedRate_optimal a b scale p m t)
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc,
    ← Nat.mul_assoc, ← Nat.mul_assoc] at ge
  unfold mixedBudget
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.le_antisymm le ge

/-- Midpoint concavity on the integer lattice of caps. -/
theorem mixedBudget_midpoint (a b : List Nat) (scale p m i j : Nat)
    (hp : i ≤ p) (hm : j ≤ m) :
    mixedBudget a b scale (p-i) (m-j) + mixedBudget a b scale (p+i) (m+j) ≤
      2 * mixedBudget a b scale p m := by
  have h := (mixedBudget_split a b scale (p-i) (p+i) (m-j) (m+j)).1
  rw [show p-i+(p+i) = 2*p by omega, show m-j+(m+j) = 2*m by omega,
    mixedBudget_scaleCaps] at h
  exact h

/-- A strictly higher mass per pile forces every minimizing rate
    to be at most every minimizing rate at the lower ratio. -/
theorem mixedBudget_rate_order (a b : List Nat) (scale p q m n r t : Nat)
    (ratio : q*m < p*n)
    (first : mixedBudget a b scale p m = m*r + p*mixedFee a b scale r)
    (second : mixedBudget a b scale q n = n*t + q*mixedFee a b scale t) : t ≤ r := by
  have left : mixedBudget a b scale p m ≤ m*t + p*mixedFee a b scale t :=
    bestMixedRate_optimal a b scale p m t
  have right : mixedBudget a b scale q n ≤ n*r + q*mixedFee a b scale r :=
    bestMixedRate_optimal a b scale q n r
  rw [first] at left
  rw [second] at right
  have h := Nat.mul_le_mul_left q left
  have g := Nat.mul_le_mul_left p right
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h g
  rw [Nat.mul_comm q p] at h
  apply Nat.le_of_mul_le_mul_left (c := p*n-q*m) _ (by omega)
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

/-- Extra mass costs at least as much when the pile cap is larger. -/
theorem mixedBudget_supermodular (a b : List Nat) (scale p q m n : Nat)
    (hp : p ≤ q) (hm : m ≤ n) :
    mixedBudget a b scale p n + mixedBudget a b scale q m ≤
      mixedBudget a b scale p m + mixedBudget a b scale q n := by
  let r := bestMixedRate a b scale p m
  let t := bestMixedRate a b scale q n
  let f := mixedFee a b scale
  change _ ≤ m*r + p*f r + (n*t + q*f t)
  have opt (i j k : Nat) : mixedBudget a b scale i j ≤ j*k + i*f k :=
    bestMixedRate_optimal a b scale i j k
  rcases Nat.le_total r t with h | h
  · have cmp := Nat.mul_le_mul_left (n-m) h
    rw [Nat.sub_mul, Nat.sub_mul] at cmp
    have low := Nat.mul_le_mul_right r hm
    have high := Nat.mul_le_mul_right t hm
    exact Nat.le_trans (Nat.add_le_add (opt p n r) (opt q m t)) (by omega)
  · have mono : f r ≤ f t := by
      apply (mixedFee_le a b scale r (f t) 0).mpr
      intro ds
      have bound := (mixedFee_le a b scale t (f t) 0).mp (Nat.le_refl _) ds
      have cmp := Nat.mul_le_mul_right ds.sum h
      omega
    have cmp := Nat.mul_le_mul_left (q-p) mono
    rw [Nat.sub_mul, Nat.sub_mul] at cmp
    have low := Nat.mul_le_mul_right (f r) hp
    have high := Nat.mul_le_mul_right (f t) hp
    exact Nat.le_trans (Nat.add_le_add (opt p n t) (opt q m r)) (by omega)

/-- Transfer d units toward the lower mass-per-pile ratio without
    crossing it. The rate difference gives a guaranteed gain. -/
theorem mixedBudget_transfer (a b : List Nat) (scale p q m n d : Nat)
    (gap : q*(m+d) < p*n) :
    let r := bestMixedRate a b scale p (m+d)
    let t := bestMixedRate a b scale q n
    mixedBudget a b scale p m + mixedBudget a b scale q (n+d) + d*(r-t) ≤
      mixedBudget a b scale p (m+d) + mixedBudget a b scale q n := by
  intro r t
  let f := mixedFee a b scale
  have order : t ≤ r := mixedBudget_rate_order a b scale p q (m+d) n r t gap rfl rfl
  have left : mixedBudget a b scale p m ≤ m*r + p*f r :=
    bestMixedRate_optimal a b scale p m r
  have right : mixedBudget a b scale q (n+d) ≤ (n+d)*t + q*f t :=
    bestMixedRate_optimal a b scale q (n+d) t
  change _ ≤ (m+d)*r + p*f r + (n*t + q*f t)
  rw [Nat.add_mul] at right
  rw [Nat.add_mul, Nat.mul_sub_left_distrib]
  have := Nat.mul_le_mul_left d order
  omega

/-- Equal positive pile ratios give identical sets of optimal rates.
    This includes ties at the boundary of a balancing transfer. -/
theorem mixedBudget_same_ratio (a b : List Nat) (scale p q m n r : Nat)
    (hp : 0 < p) (hq : 0 < q) (ratio : q*m = p*n) :
    mixedBudget a b scale p m = m*r + p*mixedFee a b scale r ↔
    mixedBudget a b scale q n = n*r + q*mixedFee a b scale r := by
  have eq : q * mixedBudget a b scale p m = p * mixedBudget a b scale q n := by
    rw [← mixedBudget_scaleCaps, ← mixedBudget_scaleCaps, ratio, Nat.mul_comm q p]
  have cost : q*(m*r + p*mixedFee a b scale r) =
      p*(n*r + q*mixedFee a b scale r) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc, ratio, Nat.mul_comm q p]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← eq, h, cost]
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [eq, h, cost]

theorem mixedBudget_balance (a b : List Nat) (scale p q m n d : Nat)
    (hp : 0 < p) (hq : 0 < q) (gap : q*(m+d) ≤ p*n) :
    mixedBudget a b scale p m + mixedBudget a b scale q (n+d) ≤
      mixedBudget a b scale p (m+d) + mixedBudget a b scale q n := by
  rcases Nat.lt_or_eq_of_le gap with strict | equal
  · exact Nat.le_trans (Nat.le_add_right _ _) (mixedBudget_transfer a b scale p q m n d strict)
  let r := bestMixedRate a b scale p (m+d)
  have common := (mixedBudget_same_ratio a b scale p q (m+d) n r hp hq equal).mp rfl
  have split := mixedBudget_split a b scale p q (m+d) n
  have exactCost := split.2.mpr ⟨r,rfl,common⟩
  rw [exactCost, show m+d+n = m+(n+d) by omega]
  exact (mixedBudget_split a b scale p q m (n+d)).1

/-- At fixed total mass, only the two integer splits bracketing
    proportional allocation need be tested. -/
theorem mixedBudget_two_splits (a b : List Nat) (scale p q total k : Nat)
    (hp : 0 < p) (hq : 0 < q) (room : k < total)
    (below : q*k ≤ p*(total-k)) (above : p*(total-(k+1)) ≤ q*(k+1)) :
    let value := fun i => mixedBudget a b scale p i + mixedBudget a b scale q (total-i)
    ∀ i ≤ total, value i ≤ max (value k) (value (k+1)) := by
  intro value i hi
  by_cases small : i ≤ k
  · apply Nat.le_trans _ (Nat.le_max_left _ _)
    have h := mixedBudget_balance a b scale p q i (total-k) (k-i) hp hq
      (by rw [show i+(k-i) = k by omega]; exact below)
    rw [show total-k+(k-i) = total-i by omega, show i+(k-i) = k by omega] at h
    exact h
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have h := mixedBudget_balance a b scale q p (total-i) (k+1) (i-(k+1)) hq hp
      (by rw [show total-i+(i-(k+1)) = total-(k+1) by omega]; exact above)
    rw [show k+1+(i-(k+1)) = i by omega,
      show total-i+(i-(k+1)) = total-(k+1) by omega] at h
    unfold value
    omega

/-- Compute a maximizing split with one division and one comparison.
    Truncating the second candidate handles zero total mass. -/
theorem mixedBudget_argmax (a b : List Nat) (scale p q total : Nat)
    (hp : 0 < p) (hq : 0 < q) :
    let value := fun i => mixedBudget a b scale p i + mixedBudget a b scale q (total-i)
    let k := p*total / (p+q)
    let j := min (k+1) total
    let best := if value k < value j then j else k
    best ≤ total ∧ ∀ i ≤ total, value i ≤ value best := by
  intro value k j best
  by_cases zero : total = 0
  · subst total
    simp [best,j,k]
  have pos : 0 < p+q := by omega
  have room : k < total := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm total, Nat.add_mul]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hq (by omega))
  have lo : (p+q)*k ≤ p*total := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hi : p*total < (p+q)*(k+1) := Nat.lt_mul_div_succ _ pos
  rw [Nat.add_mul] at lo hi
  have bound := mixedBudget_two_splits a b scale p q total k hp hq room
    (by rw [Nat.mul_sub_left_distrib]; omega)
    (by rw [Nat.mul_sub_left_distrib]; omega)
  have next : j = k+1 := Nat.min_eq_left room
  unfold best
  rw [next]
  split <;> constructor
  · omega
  · intro i h
    have le : value i ≤ max (value k) (value (k+1)) := bound i h
    omega
  · omega
  · intro i h
    have le : value i ≤ max (value k) (value (k+1)) := bound i h
    omega

theorem mixedBudget_pool_iff (a b : List Nat) (scale p q total : Nat)
    (hp : 0 < p) (hq : 0 < q) :
    let value := fun i => mixedBudget a b scale p i + mixedBudget a b scale q (total-i)
    let k := p*total / (p+q)
    let j := min (k+1) total
    let best := if value k < value j then j else k
    (∃ i ≤ total, value i = mixedBudget a b scale (p+q) total) ↔
      ∃ r, mixedBudget a b scale p best = best*r + p*mixedFee a b scale r ∧
        mixedBudget a b scale q (total-best) = (total-best)*r + q*mixedFee a b scale r := by
  intro value k j best
  have h := mixedBudget_argmax a b scale p q total hp hq
  have hb : best ≤ total := h.1
  have hs := mixedBudget_split a b scale p q best (total-best)
  simp only [Nat.add_sub_of_le hb] at hs
  refine Iff.trans ?_ hs.2
  constructor
  · rintro ⟨i,hi,eq⟩
    exact Nat.le_antisymm hs.1 (Nat.le_trans (Nat.le_of_eq eq.symm) (h.2 i hi))
  · exact fun eq => ⟨best,hb,eq⟩

/-- For any finite partition, the pooled optimizer alone detects equality. -/
theorem mixedBudget_partition (a b : List Nat) (scale : Nat) (caps : List (Nat × Nat)) :
    let budget := fun c : Nat × Nat => mixedBudget a b scale c.1 c.2
    let p := (caps.map Prod.fst).sum
    let m := (caps.map Prod.snd).sum
    let r := bestMixedRate a b scale p m
    (caps.map budget).sum ≤ mixedBudget a b scale p m ∧
      ((caps.map budget).sum = mixedBudget a b scale p m ↔
        ∀ c ∈ caps, budget c = c.2*r + c.1*mixedFee a b scale r) := by
  intro budget p m r
  let cost := fun c : Nat × Nat => c.2*r + c.1*mixedFee a b scale r
  have aux (xs : List (Nat × Nat)) :
      (xs.map budget).sum ≤ (xs.map Prod.snd).sum*r + (xs.map Prod.fst).sum*mixedFee a b scale r ∧
      ((xs.map budget).sum = (xs.map Prod.snd).sum*r + (xs.map Prod.fst).sum*mixedFee a b scale r ↔
        ∀ c ∈ xs, budget c = cost c) := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      have le : budget c ≤ cost c := bestMixedRate_optimal a b scale c.1 c.2 r
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, List.forall_mem_cons]
      unfold cost at *
      obtain ⟨bound,eq⟩ := ih
      rw [← eq]
      omega
  exact aux caps

/-- Each cap where the pooled rate is suboptimal costs at least one unit.
The sum of local losses accounts for the entire difference. -/
theorem mixedBudget_partitionLoss (a b : List Nat) (scale : Nat) (caps : List (Nat × Nat)) :
    let budget := fun c : Nat × Nat => mixedBudget a b scale c.1 c.2
    let p := (caps.map Prod.fst).sum
    let m := (caps.map Prod.snd).sum
    let r := bestMixedRate a b scale p m
    let loss := fun c : Nat × Nat => c.2*r + c.1*mixedFee a b scale r - budget c
    (caps.map budget).sum + (caps.map loss).sum = mixedBudget a b scale p m ∧
      (caps.filter (fun c => 0 < loss c)).length ≤ (caps.map loss).sum := by
  intro budget p m r loss
  have aux (xs : List (Nat × Nat)) :
      (xs.map budget).sum + (xs.map loss).sum =
        (xs.map Prod.snd).sum*r + (xs.map Prod.fst).sum*mixedFee a b scale r ∧
      (xs.filter (fun c => 0 < loss c)).length ≤ (xs.map loss).sum := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      have le : budget c ≤ c.2*r + c.1*mixedFee a b scale r :=
        bestMixedRate_optimal a b scale c.1 c.2 r
      have localEq : budget c + loss c = c.2*r + c.1*mixedFee a b scale r :=
        Nat.add_sub_of_le le
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, List.filter_cons]
      split
      · rename_i h
        have pos : 0 < loss c := of_decide_eq_true h
        simp only [List.length_cons]
        omega
      · omega
  exact aux caps

/-- Near equality limits the number of parts with a given loss,
counting repeated caps separately. -/
theorem mixedBudget_nearOptimal (a b : List Nat) (scale : Nat) (caps : List (Nat × Nat)) (threshold slack : Nat) :
    let budget := fun c : Nat × Nat => mixedBudget a b scale c.1 c.2
    let p := (caps.map Prod.fst).sum
    let m := (caps.map Prod.snd).sum
    let r := bestMixedRate a b scale p m
    let loss := fun c : Nat × Nat => c.2*r + c.1*mixedFee a b scale r - budget c
    mixedBudget a b scale p m ≤ (caps.map budget).sum + slack →
      (caps.filter (fun c => threshold ≤ loss c)).length * threshold ≤ slack := by
  intro budget p m r loss near
  have count (xs : List (Nat × Nat)) :
      (xs.filter (fun c => threshold ≤ loss c)).length * threshold ≤ (xs.map loss).sum := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split
      · rename_i h
        have large : threshold ≤ loss c := of_decide_eq_true h
        rw [List.length_cons, Nat.succ_mul]
        omega
      · omega
  have eq : (caps.map budget).sum + (caps.map loss).sum = mixedBudget a b scale p m :=
    (mixedBudget_partitionLoss a b scale caps).1
  exact Nat.le_trans (count caps) (by omega)

/-- Discard at most the gap in units. Every subfamily of the
remaining caps then attains its own pooled budget exactly. -/
theorem mixedBudget_exactCore (a b : List Nat) (scale : Nat) (caps : List (Nat × Nat)) (slack : Nat) :
    let budget := fun c : Nat × Nat => mixedBudget a b scale c.1 c.2
    let p := (caps.map Prod.fst).sum
    let m := (caps.map Prod.snd).sum
    mixedBudget a b scale p m ≤ (caps.map budget).sum + slack →
      ∃ core : List (Nat × Nat), core.Sublist caps ∧ caps.length ≤ core.length + slack ∧
        ∀ xs : List (Nat × Nat), xs ⊆ core →
          (xs.map budget).sum = mixedBudget a b scale (xs.map Prod.fst).sum (xs.map Prod.snd).sum := by
  intro budget p m near
  let r := bestMixedRate a b scale p m
  let cost := fun c : Nat × Nat => c.2*r + c.1*mixedFee a b scale r
  let good := fun c => decide (budget c = cost c)
  have bound := mixedBudget_nearOptimal a b scale caps 1 slack near
  have size (xs : List (Nat × Nat)) : xs.length = (xs.filter good).length +
      (xs.filter (fun c => 1 ≤ cost c - budget c)).length := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      have le : budget c ≤ cost c := bestMixedRate_optimal a b scale c.1 c.2 r
      simp only [List.filter_cons, List.length_cons]
      by_cases eq : budget c = cost c
      · have g : good c = true := decide_eq_true eq
        simp [g, eq] <;> omega
      · have g : good c = false := decide_eq_false eq
        have pos : 1 ≤ cost c - budget c := by omega
        simp [g, pos] <;> omega
  refine ⟨caps.filter good,List.filter_sublist,?_,?_⟩
  · rw [size caps]
    rw [Nat.mul_one] at bound
    exact Nat.add_le_add_left bound _
  intro xs sub
  have sum (ys : List (Nat × Nat)) (h : ys ⊆ caps.filter good) :
      (ys.map budget).sum = (ys.map Prod.snd).sum*r + (ys.map Prod.fst).sum*mixedFee a b scale r := by
    induction ys with
    | nil => simp
    | cons c ys ih =>
      have eq : budget c = cost c := of_decide_eq_true (List.mem_filter.mp (h List.mem_cons_self)).2
      have tail := ih (fun {_} mem => h (List.mem_cons_of_mem _ mem))
      unfold cost at eq
      simp only [List.sum_cons,List.map_cons,Nat.add_mul]
      omega
  refine Nat.le_antisymm (mixedBudget_partition a b scale xs).1 ?_
  rw [sum xs sub]
  exact bestMixedRate_optimal a b scale _ _ r

/-- Removing any sublist cannot increase the pooling gap. -/
theorem mixedBudget_sublistGap (a b : List Nat) (scale : Nat)
    (xs caps : List (Nat × Nat)) (sub : xs.Sublist caps) :
    let budget := fun c : Nat × Nat => mixedBudget a b scale c.1 c.2
    let pooled := fun ys : List (Nat × Nat) =>
      mixedBudget a b scale (ys.map Prod.fst).sum (ys.map Prod.snd).sum
    pooled xs - (xs.map budget).sum ≤ pooled caps - (caps.map budget).sum := by
  intro budget pooled
  let r := bestMixedRate a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum
  let loss := fun c : Nat × Nat => c.2*r + c.1*mixedFee a b scale r - budget c
  have eq : (caps.map budget).sum + (caps.map loss).sum = pooled caps :=
    (mixedBudget_partitionLoss a b scale caps).1
  have mono (us vs : List (Nat × Nat)) (h : us.Sublist vs) : (us.map loss).sum ≤ (vs.map loss).sum := by
    induction h with
    | slnil => exact Nat.le_refl _
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
    | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
  have monotone := mono xs caps sub
  have cost (ys : List (Nat × Nat)) :
      (ys.map budget).sum + (ys.map loss).sum =
        (ys.map Prod.snd).sum*r + (ys.map Prod.fst).sum*mixedFee a b scale r := by
    induction ys with
    | nil => simp
    | cons c ys ih =>
      have localEq : budget c + loss c = c.2*r + c.1*mixedFee a b scale r :=
        Nat.add_sub_of_le (bestMixedRate_optimal a b scale c.1 c.2 r)
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      omega
  have bound : pooled xs ≤ (xs.map budget).sum + (xs.map loss).sum := by
    rw [cost]
    exact bestMixedRate_optimal a b scale _ _ r
  omega

/-- Pooling in stages separates the losses within blocks from the
additional loss between blocks, including empty blocks. -/
theorem mixedBudget_blockGap (a b : List Nat) (scale : Nat)
    (blocks : List (List (Nat × Nat))) :
    let budget := fun c : Nat × Nat => mixedBudget a b scale c.1 c.2
    let combine := fun xs : List (Nat × Nat) =>
      ((xs.map Prod.fst).sum, (xs.map Prod.snd).sum)
    let gap := fun xs => budget (combine xs) - (xs.map budget).sum
    gap blocks.flatten = (blocks.map gap).sum + gap (blocks.map combine) := by
  intro budget combine gap
  have totals (bs : List (List (Nat × Nat))) :
      combine bs.flatten = combine (bs.map combine) := by
    induction bs with
    | nil => rfl
    | cons xs bs ih =>
      unfold combine at *
      simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      simp only [Prod.mk.injEq] at ih
      rw [ih.1,ih.2]
  have within (bs : List (List (Nat × Nat))) :
      (bs.flatten.map budget).sum + (bs.map gap).sum = ((bs.map combine).map budget).sum := by
    induction bs with
    | nil => rfl
    | cons xs bs ih =>
      have le : (xs.map budget).sum ≤ budget (combine xs) :=
        (mixedBudget_partition a b scale xs).1
      have eq : (xs.map budget).sum + gap xs = budget (combine xs) := Nat.add_sub_of_le le
      simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      omega
  have le : ((blocks.map combine).map budget).sum ≤ budget (combine (blocks.map combine)) :=
    (mixedBudget_partition a b scale (blocks.map combine)).1
  have eq := within blocks
  change budget (combine blocks.flatten) - (blocks.flatten.map budget).sum =
    (blocks.map gap).sum + (budget (combine (blocks.map combine)) - ((blocks.map combine).map budget).sum)
  rw [totals]
  omega

/-! ## Pairwise exactness of the pooled mixed budget -/

/-- Earliest index attaining the minimum of a finite cost sequence. -/
def poolFirst (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
      let i := poolFirst cost k
      if cost (k+1) < cost i then k+1 else i

/-- Latest index attaining the minimum of a finite cost sequence. -/
def poolLast (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
      let i := poolLast cost k
      if cost (k+1) ≤ cost i then k+1 else i

theorem poolFirst_spec (cost : Nat → Nat) (k : Nat) :
    poolFirst cost k ≤ k ∧
    (∀ j, j ≤ k → cost (poolFirst cost k) ≤ cost j) ∧
    (∀ j, j ≤ k → cost j = cost (poolFirst cost k) → poolFirst cost k ≤ j) := by
  induction k with
  | zero =>
    have hz : poolFirst cost 0 = 0 := rfl
    rw [hz]
    refine ⟨Nat.le_refl _, ?_, ?_⟩
    · intro j hj
      have je : j = 0 := by omega
      rw [je]
      exact Nat.le_refl _
    · intro j _ _
      exact Nat.zero_le j
  | succ k ih =>
    obtain ⟨hik, himin, hileast⟩ := ih
    let i := poolFirst cost k
    have hi_eq : poolFirst cost k = i := rfl
    rw [hi_eq] at hik himin hileast
    have hi : i ≤ k := hik
    by_cases less : cost (k+1) < cost i
    · have hnext : poolFirst cost (k+1) = k+1 := by simp [poolFirst, i, less]
      rw [hnext]
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro j hj
        by_cases jk : j ≤ k
        · exact Nat.le_trans (Nat.le_of_lt less) (himin j jk)
        · have je : j = k+1 := by omega
          rw [je]
          exact Nat.le_refl _
      · intro j hj eq
        by_cases jk : j ≤ k
        · have le := himin j jk
          omega
        · omega
    · have hnext : poolFirst cost (k+1) = i := by simp [poolFirst, i, less]
      rw [hnext]
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj
        by_cases jk : j ≤ k
        · exact himin j jk
        · have je : j = k+1 := by omega
          rw [je]
          omega
      · intro j hj eq
        by_cases jk : j ≤ k
        · exact hileast j jk eq
        · omega

theorem poolLast_spec (cost : Nat → Nat) (k : Nat) :
    poolLast cost k ≤ k ∧
    (∀ j, j ≤ k → cost (poolLast cost k) ≤ cost j) ∧
    (∀ j, j ≤ k → cost j = cost (poolLast cost k) → j ≤ poolLast cost k) := by
  induction k with
  | zero =>
    have hz : poolLast cost 0 = 0 := rfl
    rw [hz]
    refine ⟨Nat.le_refl _, ?_, ?_⟩
    · intro j hj
      have je : j = 0 := by omega
      rw [je]
      exact Nat.le_refl _
    · intro j hj _
      exact hj
  | succ k ih =>
    obtain ⟨hik, himin, hilate⟩ := ih
    let i := poolLast cost k
    have hi_eq : poolLast cost k = i := rfl
    rw [hi_eq] at hik himin hilate
    have hi : i ≤ k := hik
    by_cases le : cost (k+1) ≤ cost i
    · have hnext : poolLast cost (k+1) = k+1 := by simp [poolLast, i, le]
      rw [hnext]
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro j hj
        by_cases jk : j ≤ k
        · exact Nat.le_trans le (himin j jk)
        · have je : j = k+1 := by omega
          rw [je]
          exact Nat.le_refl _
      · intro j hj _
        omega
    · have hnext : poolLast cost (k+1) = i := by simp [poolLast, i, le]
      rw [hnext]
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj
        by_cases jk : j ≤ k
        · exact himin j jk
        · have je : j = k+1 := by omega
          rw [je]
          omega
      · intro j hj eq
        by_cases jk : j ≤ k
        · exact hilate j jk eq
        · have je : j = k+1 := by omega
          rw [je] at eq
          omega

theorem foldl_step_le (cost : Nat → Nat) (xs : List Nat) (start limit : Nat)
    (hxs : ∀ x ∈ xs, x ≤ limit) (hstart : start ≤ limit) :
    xs.foldl (fun i j => if cost j < cost i then j else i) start ≤ limit := by
  induction xs generalizing start with
  | nil => exact hstart
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    · intro y hy
      exact hxs y (by simp [hy])
    · split
      · exact hxs x (by simp)
      · exact hstart

theorem bestMixedRate_le_scale (a b : List Nat) (scale piles mass : Nat) :
    bestMixedRate a b scale piles mass ≤ scale := by
  unfold bestMixedRate
  apply foldl_step_le (fun r => mass*r + piles*mixedFee a b scale r)
    (List.range (scale+1)) 0 scale
  · intro x hx
    exact Nat.le_of_lt_succ (List.mem_range.mp hx)
  · exact Nat.zero_le _

/-- A convex sequence attains its maximum on a finite interval at an endpoint. -/
def poolArgmax (g : Nat → Nat) (r : Nat) : Nat → Nat
  | 0 => r
  | d+1 =>
      let i := poolArgmax g r d
      if g (r+d+1) ≤ g i then i else r+d+1

theorem poolArgmax_spec (g : Nat → Nat) (r d : Nat) :
    r ≤ poolArgmax g r d ∧ poolArgmax g r d ≤ r+d ∧
    (∀ j, r ≤ j → j ≤ r+d → g j ≤ g (poolArgmax g r d)) ∧
    (∀ j, r ≤ j → j < poolArgmax g r d → g j < g (poolArgmax g r d)) := by
  induction d with
  | zero =>
    have hz : poolArgmax g r 0 = r := rfl
    refine ⟨by rw [hz]; exact Nat.le_refl _, by rw [hz]; omega, ?_, ?_⟩
    · intro j hj1 hj2
      rw [hz]
      have je : j = r := by omega
      rw [je]
      exact Nat.le_refl _
    · intro j hj1 hj2
      rw [hz] at hj2
      omega
  | succ d ih =>
    obtain ⟨hir, hid, himax, hileast⟩ := ih
    let i := poolArgmax g r d
    by_cases le : g (r+d+1) ≤ g i
    · have hr : poolArgmax g r (d+1) = i := by simp [poolArgmax, i, le]
      rw [hr]
      refine ⟨hir, by omega, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases js : j ≤ r+d
        · exact himax j hj1 js
        · have je : j = r+d+1 := by omega
          rw [je]
          exact le
      · intro j hj1 hjlt
        exact hileast j hj1 (by omega)
    · have hr : poolArgmax g r (d+1) = r+d+1 := by simp [poolArgmax, i, le]
      rw [hr]
      have greater : g i < g (r+d+1) := by omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases js : j ≤ r+d
        · exact Nat.le_trans (himax j hj1 js) (Nat.le_of_lt greater)
        · have je : j = r+d+1 := by omega
          rw [je]
          exact Nat.le_refl _
      · intro j hj1 hjlt
        have js : j ≤ r+d := by omega
        exact Nat.lt_of_le_of_lt (himax j hj1 js) greater

theorem convex_endpoint_max (g : Nat → Nat)
    (conv : ∀ i, 2 * g (i+1) ≤ g i + g (i+2))
    {r s : Nat} (hrs : r ≤ s) :
    ∀ j, r ≤ j → j ≤ s → g j ≤ max (g r) (g s) := by
  intro j hj1 hj2
  let d := s - r
  have hd : r + d = s := by omega
  let m := poolArgmax g r d
  obtain ⟨hmr, hms, hmax, hleast⟩ := poolArgmax_spec g r d
  have hm : poolArgmax g r d = m := rfl
  rw [hm] at hmr hms hmax hleast
  have hsm : m ≤ s := by omega
  have hgm : g j ≤ g m := hmax j hj1 (by omega)
  apply Nat.le_trans hgm
  have ends : m = r ∨ m = s := by
    cases Nat.eq_or_lt_of_le hmr with
    | inl equal => exact Or.inl equal.symm
    | inr lt =>
      by_cases eqs : m = s
      · exact Or.inr eqs
      · exfalso
        have mlt : m < s := Nat.lt_of_le_of_ne hsm eqs
        have c := conv (m-1)
        have hpred : m-1+1 = m := by omega
        have hpred2 : m-1+2 = m+1 := by omega
        rw [hpred, hpred2] at c
        have e1 : g (m-1) ≤ g m := hmax _ (by omega) (by omega)
        have e2 : g (m+1) ≤ g m := hmax _ (by omega) (by omega)
        have eq1 : g (m-1) = g m := by omega
        have strict := hleast (m-1) (by omega) (by omega)
        omega
  rcases ends with eqr | eqs
  · rw [eqr]
    exact Nat.le_max_left _ _
  · rw [eqs]
    exact Nat.le_max_right _ _

theorem convex_flat (g : Nat → Nat)
    (conv : ∀ i, 2 * g (i+1) ≤ g i + g (i+2))
    {r s i : Nat} (hr : r ≤ i) (hi : i ≤ s)
    (lower : ∀ j, r ≤ j → j ≤ s → g r ≤ g j)
    (eq : g s = g r) : g i = g r := by
  have upper := convex_endpoint_max g conv (Nat.le_trans hr hi) i hr hi
  rw [eq, Nat.max_self] at upper
  exact Nat.le_antisymm upper (lower i hr hi)

def capCost (a b : List Nat) (scale : Nat) (c : Nat × Nat) (r : Nat) : Nat :=
  c.2 * r + c.1 * mixedFee a b scale r

def capFirst (a b : List Nat) (scale : Nat) (c : Nat × Nat) : Nat :=
  poolFirst (capCost a b scale c) scale

def capLast (a b : List Nat) (scale : Nat) (c : Nat × Nat) : Nat :=
  poolLast (capCost a b scale c) scale

def IsBudgetMin (a b : List Nat) (scale : Nat) (c : Nat × Nat) (r : Nat) : Prop :=
  capCost a b scale c r = mixedBudget a b scale c.1 c.2

theorem capCost_convex (a b : List Nat) (scale : Nat) (c : Nat × Nat) (i : Nat) :
    2 * capCost a b scale c (i+1) ≤
      capCost a b scale c i + capCost a b scale c (i+2) := by
  have h := Nat.mul_le_mul_left c.1 (mixedFee_convex a b scale i)
  rw [Nat.mul_add] at h
  have h' : 2 * (c.1 * mixedFee a b scale (i+1)) ≤
      c.1 * mixedFee a b scale i + c.1 * mixedFee a b scale (i+2) := by
    rw [Nat.mul_left_comm 2 c.1]
    exact h
  unfold capCost
  simp only [Nat.mul_add, Nat.mul_one]
  omega

theorem capCost_ge_budget (a b : List Nat) (scale : Nat) (c : Nat × Nat) (r : Nat) :
    mixedBudget a b scale c.1 c.2 ≤ capCost a b scale c r := by
  unfold capCost mixedBudget
  exact bestMixedRate_optimal a b scale c.1 c.2 r

theorem capFirst_min (a b : List Nat) (scale : Nat) (c : Nat × Nat) :
    IsBudgetMin a b scale c (capFirst a b scale c) := by
  unfold IsBudgetMin
  have spec := poolFirst_spec (capCost a b scale c) scale
  have bestLe := bestMixedRate_le_scale a b scale c.1 c.2
  have hcost := spec.2.1 (bestMixedRate a b scale c.1 c.2) bestLe
  have hbudget : capCost a b scale c (bestMixedRate a b scale c.1 c.2) =
      mixedBudget a b scale c.1 c.2 := rfl
  have hle : capCost a b scale c (capFirst a b scale c) ≤
      mixedBudget a b scale c.1 c.2 := by
    rw [← hbudget]
    exact hcost
  have hge := capCost_ge_budget a b scale c (capFirst a b scale c)
  exact Nat.le_antisymm hle hge

theorem capLast_min (a b : List Nat) (scale : Nat) (c : Nat × Nat) :
    IsBudgetMin a b scale c (capLast a b scale c) := by
  unfold IsBudgetMin
  have spec := poolLast_spec (capCost a b scale c) scale
  have bestLe := bestMixedRate_le_scale a b scale c.1 c.2
  have hcost := spec.2.1 (bestMixedRate a b scale c.1 c.2) bestLe
  have hbudget : capCost a b scale c (bestMixedRate a b scale c.1 c.2) =
      mixedBudget a b scale c.1 c.2 := rfl
  have hle : capCost a b scale c (capLast a b scale c) ≤
      mixedBudget a b scale c.1 c.2 := by
    rw [← hbudget]
    exact hcost
  have hge := capCost_ge_budget a b scale c (capLast a b scale c)
  exact Nat.le_antisymm hle hge

theorem capFirst_le_scale (a b : List Nat) (scale : Nat) (c : Nat × Nat) :
    capFirst a b scale c ≤ scale :=
  (poolFirst_spec (capCost a b scale c) scale).1

theorem capLast_le_scale (a b : List Nat) (scale : Nat) (c : Nat × Nat) :
    capLast a b scale c ≤ scale :=
  (poolLast_spec (capCost a b scale c) scale).1

theorem isMin_interval (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r s t : Nat} (hr : IsBudgetMin a b scale c r)
    (hs : IsBudgetMin a b scale c s) (hrt : r ≤ t) (hts : t ≤ s) :
    IsBudgetMin a b scale c t := by
  unfold IsBudgetMin at *
  have conv := capCost_convex a b scale c
  have lower : ∀ j, r ≤ j → j ≤ s → capCost a b scale c r ≤ capCost a b scale c j := by
    intro j _ _
    rw [hr]
    exact capCost_ge_budget a b scale c j
  have eq : capCost a b scale c s = capCost a b scale c r := by rw [hs, hr]
  have flat := convex_flat (capCost a b scale c) conv hrt hts lower eq
  rw [flat, hr]

theorem capFirst_le_of_isMin (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r : Nat} (h : IsBudgetMin a b scale c r) (hr : r ≤ scale) :
    capFirst a b scale c ≤ r := by
  have spec := poolFirst_spec (capCost a b scale c) scale
  have eq : capCost a b scale c r = capCost a b scale c (capFirst a b scale c) := by
    unfold IsBudgetMin at h
    rw [h, capFirst_min]
  exact spec.2.2 r hr eq

theorem le_capLast_of_isMin (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r : Nat} (h : IsBudgetMin a b scale c r) (hr : r ≤ scale) :
    r ≤ capLast a b scale c := by
  have spec := poolLast_spec (capCost a b scale c) scale
  have eq : capCost a b scale c r = capCost a b scale c (capLast a b scale c) := by
    unfold IsBudgetMin at h
    rw [h, capLast_min]
  exact spec.2.2 r hr eq

theorem isMin_iff_bounds (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r : Nat} (hr : r ≤ scale) :
    IsBudgetMin a b scale c r ↔
      capFirst a b scale c ≤ r ∧ r ≤ capLast a b scale c := by
  constructor
  · intro h
    exact ⟨capFirst_le_of_isMin a b scale c h hr,
      le_capLast_of_isMin a b scale c h hr⟩
  · rintro ⟨lo, hi⟩
    exact isMin_interval a b scale c (capFirst_min a b scale c)
      (capLast_min a b scale c) lo hi

theorem pair_exact_iff_common (a b : List Nat) (scale : Nat) (c d : Nat × Nat) :
    mixedBudget a b scale (c.1+d.1) (c.2+d.2) =
      mixedBudget a b scale c.1 c.2 + mixedBudget a b scale d.1 d.2 ↔
    ∃ r, IsBudgetMin a b scale c r ∧ IsBudgetMin a b scale d r := by
  have split := (mixedBudget_split a b scale c.1 d.1 c.2 d.2).2
  constructor
  · intro h
    have h' : mixedBudget a b scale c.1 c.2 + mixedBudget a b scale d.1 d.2 =
        mixedBudget a b scale (c.1+d.1) (c.2+d.2) := h.symm
    obtain ⟨r, hc, hd⟩ := split.mp h'
    exact ⟨r, hc.symm, hd.symm⟩
  · rintro ⟨r, hc, hd⟩
    exact (split.mpr ⟨r, hc.symm, hd.symm⟩).symm

theorem foldr_max_spec (f : Nat × Nat → Nat) (c : Nat × Nat) (cs : List (Nat × Nat)) :
    (∀ d ∈ c::cs, f d ≤ cs.foldr (fun y acc => max (f y) acc) (f c)) ∧
    (∃ d ∈ c::cs, f d = cs.foldr (fun y acc => max (f y) acc) (f c)) := by
  induction cs generalizing c with
  | nil =>
    refine ⟨?_, ⟨c, by simp, rfl⟩⟩
    intro d hd
    rcases List.mem_singleton.mp hd with rfl
    exact Nat.le_refl _
  | cons y ys ih =>
    obtain ⟨hb, d, hd, he⟩ := ih c
    have hfold : (y::ys).foldr (fun z acc => max (f z) acc) (f c) =
        max (f y) (ys.foldr (fun z acc => max (f z) acc) (f c)) := by
      simp
    rw [hfold]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (hb x (List.mem_cons_self)) (Nat.le_max_right _ _)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (hb x (List.mem_cons_of_mem c hx)) (Nat.le_max_right _ _)
    · by_cases cmp : f y ≤ ys.foldr (fun z acc => max (f z) acc) (f c)
      · have lift : d ∈ c :: y :: ys := by
          rcases List.mem_cons.mp hd with hdc | hdys
          · exact List.mem_cons.mpr (Or.inl hdc)
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hdys)))
        refine ⟨d, lift, ?_⟩
        rw [he, Nat.max_eq_right cmp]
      · have lt : ys.foldr (fun z acc => max (f z) acc) (f c) < f y := by omega
        refine ⟨y, by simp, ?_⟩
        rw [Nat.max_eq_left (Nat.le_of_lt lt)]

theorem foldr_min_spec (f : Nat × Nat → Nat) (c : Nat × Nat) (cs : List (Nat × Nat)) :
    (∀ d ∈ c::cs, cs.foldr (fun y acc => min (f y) acc) (f c) ≤ f d) ∧
    (∃ d ∈ c::cs, f d = cs.foldr (fun y acc => min (f y) acc) (f c)) := by
  induction cs generalizing c with
  | nil =>
    refine ⟨?_, ⟨c, by simp, rfl⟩⟩
    intro d hd
    rcases List.mem_singleton.mp hd with rfl
    exact Nat.le_refl _
  | cons y ys ih =>
    obtain ⟨hb, d, hd, he⟩ := ih c
    have hfold : (y::ys).foldr (fun z acc => min (f z) acc) (f c) =
        min (f y) (ys.foldr (fun z acc => min (f z) acc) (f c)) := by
      simp
    rw [hfold]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (Nat.min_le_right _ _) (hb x (List.mem_cons_self))
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.min_le_left _ _
        · exact Nat.le_trans (Nat.min_le_right _ _) (hb x (List.mem_cons_of_mem c hx))
    · by_cases cmp : f y ≤ ys.foldr (fun z acc => min (f z) acc) (f c)
      · refine ⟨y, by simp, ?_⟩
        rw [Nat.min_eq_left cmp]
      · have gt : ys.foldr (fun z acc => min (f z) acc) (f c) < f y := by omega
        have lift : d ∈ c :: y :: ys := by
          rcases List.mem_cons.mp hd with hdc | hdys
          · exact List.mem_cons.mpr (Or.inl hdc)
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hdys)))
        refine ⟨d, lift, ?_⟩
        rw [he, Nat.min_eq_right (Nat.le_of_lt gt)]

theorem mixedBudget_zero (a b : List Nat) (scale : Nat) :
    mixedBudget a b scale 0 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  simp [mixedBudget]

theorem mixedBudget_sum_tight (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) (r : Nat)
    (tight : ∀ c ∈ caps, IsBudgetMin a b scale c r) :
    (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum =
      mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum := by
  have sumCost : (caps.map (fun c => capCost a b scale c r)).sum =
      (caps.map Prod.snd).sum * r + (caps.map Prod.fst).sum * mixedFee a b scale r := by
    induction caps with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun x hx => tight x (by simp [hx]))]
      unfold capCost
      rw [Nat.add_mul, Nat.add_mul]
      omega
  have sumBudget : (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum =
      (caps.map (fun c => capCost a b scale c r)).sum := by
    clear sumCost
    induction caps with
    | nil => rfl
    | cons c cs ih =>
      have hc : capCost a b scale c r = mixedBudget a b scale c.1 c.2 :=
        tight c (by simp)
      have tail : (cs.map (fun c => mixedBudget a b scale c.1 c.2)).sum =
          (cs.map (fun c => capCost a b scale c r)).sum :=
        ih (fun x hx => tight x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, tail]
      rw [hc]
  have opt : mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum ≤
      (caps.map Prod.snd).sum * r + (caps.map Prod.fst).sum * mixedFee a b scale r := by
    have h := bestMixedRate_optimal a b scale
      (caps.map Prod.fst).sum (caps.map Prod.snd).sum r
    simpa [mixedBudget] using h
  have upper : mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum ≤
      (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum := by
    rw [sumBudget, sumCost]
    exact opt
  exact Nat.le_antisymm (mixedBudget_partition a b scale caps).1 upper

theorem mixedBudget_pairwise_exact (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat))
    (pair : ∀ c ∈ caps, ∀ d ∈ caps,
      mixedBudget a b scale (c.1+d.1) (c.2+d.2) =
        mixedBudget a b scale c.1 c.2 + mixedBudget a b scale d.1 d.2) :
    (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum =
      mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum := by
  cases caps with
  | nil => simp [mixedBudget_zero a b scale]
  | cons c0 cs =>
    let L := cs.foldr (fun y acc => max (capFirst a b scale y) acc)
      (capFirst a b scale c0)
    let U := cs.foldr (fun y acc => min (capLast a b scale y) acc)
      (capLast a b scale c0)
    have Ldef : L = cs.foldr (fun y acc => max (capFirst a b scale y) acc)
        (capFirst a b scale c0) := rfl
    have Udef : U = cs.foldr (fun y acc => min (capLast a b scale y) acc)
        (capLast a b scale c0) := rfl
    have hmax := foldr_max_spec (capFirst a b scale) c0 cs
    have hmin := foldr_min_spec (capLast a b scale) c0 cs
    obtain ⟨dL, hdLmem, hdLeq⟩ := hmax.2
    obtain ⟨dU, hdUmem, hdUeq⟩ := hmin.2
    have pairEq := pair dL hdLmem dU hdUmem
    obtain ⟨r0, hLmin, hUmin⟩ := (pair_exact_iff_common a b scale dL dU).mp pairEq
    have common : ∃ r, r ≤ scale ∧
        IsBudgetMin a b scale dL r ∧ IsBudgetMin a b scale dU r := by
      by_cases small : r0 ≤ scale
      · exact ⟨r0, small, hLmin, hUmin⟩
      · have gt : scale < r0 := by omega
        have leftLo := capFirst_le_scale a b scale dL
        have rightLo := capFirst_le_scale a b scale dU
        have leftMin := isMin_interval a b scale dL
          (capFirst_min a b scale dL) hLmin leftLo (Nat.le_of_lt gt)
        have rightMin := isMin_interval a b scale dU
          (capFirst_min a b scale dU) hUmin rightLo (Nat.le_of_lt gt)
        exact ⟨scale, Nat.le_refl _, leftMin, rightMin⟩
    obtain ⟨r, hrscale, hLmin, hUmin⟩ := common
    have Llo : capFirst a b scale dL ≤ r :=
      (isMin_iff_bounds a b scale dL hrscale).mp hLmin |>.1
    have Uhi : r ≤ capLast a b scale dU :=
      (isMin_iff_bounds a b scale dU hrscale).mp hUmin |>.2
    have LleU : L ≤ U := by
      rw [Ldef, Udef, ← hdLeq, ← hdUeq]
      exact Nat.le_trans Llo Uhi
    have Lscale : L ≤ scale := by
      rw [Ldef, ← hdLeq]
      exact capFirst_le_scale a b scale dL
    have allTight : ∀ c ∈ c0::cs, IsBudgetMin a b scale c L := by
      intro c hc
      have lower : capFirst a b scale c ≤ L := by
        rw [Ldef]
        exact hmax.1 c hc
      have upper : L ≤ capLast a b scale c := by
        have ule : U ≤ capLast a b scale c := by
          rw [Udef]
          exact hmin.1 c hc
        exact Nat.le_trans LleU ule
      exact (isMin_iff_bounds a b scale c Lscale).mpr ⟨lower, upper⟩
    exact mixedBudget_sum_tight a b scale (c0::cs) L allTight

theorem mixedBudget_pairwise_exact_iff (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) :
    (∀ c ∈ caps, ∀ d ∈ caps,
      mixedBudget a b scale (c.1+d.1) (c.2+d.2) =
        mixedBudget a b scale c.1 c.2 + mixedBudget a b scale d.1 d.2) ↔
    (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum =
      mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum := by
  constructor
  · exact mixedBudget_pairwise_exact a b scale caps
  · intro global c hc d hd
    have partition := (mixedBudget_partition a b scale caps).2.mp global
    have hcmin : IsBudgetMin a b scale c
        (bestMixedRate a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum) :=
      (partition c hc).symm
    have hdmin : IsBudgetMin a b scale d
        (bestMixedRate a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum) :=
      (partition d hd).symm
    exact (pair_exact_iff_common a b scale c d).mpr
      ⟨_, hcmin, hdmin⟩

/-! ## Sharp pooling loss and extreme-pair tests -/

theorem map_sum_mem_le {α : Type} (f : α → Nat) {x : α} :
    ∀ xs : List α, x ∈ xs → f x ≤ (xs.map f).sum := by
  intro xs
  induction xs with
  | nil => intro h; cases h
  | cons z zs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | hz
    · simp
    · have h0 := ih hz
      simp only [List.map_cons, List.sum_cons]
      omega

theorem map_sum_two_le {α : Type} (f : α → Nat) {x y : α} (hne : x ≠ y) :
    ∀ xs : List α, x ∈ xs → y ∈ xs → f x + f y ≤ (xs.map f).sum := by
  intro xs
  induction xs with
  | nil => intro hx; cases hx
  | cons z zs ih =>
    intro hx hy
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · have hle := map_sum_mem_le f zs hy'
        simp only [List.map_cons, List.sum_cons]
        omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hle := map_sum_mem_le f zs hx'
        simp only [List.map_cons, List.sum_cons]
        omega
      · have hle := ih hx' hy'
        simp only [List.map_cons, List.sum_cons]
        omega

theorem map_sum_add_excesses_le {α : Type} (f g : α → Nat) (xs : List α)
    (hfg : ∀ z ∈ xs, f z ≤ g z)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y)
    (dx dy : Nat) (hxle : f x + dx ≤ g x) (hyle : f y + dy ≤ g y) :
    (xs.map f).sum + dx + dy ≤ (xs.map g).sum := by
  let e := fun z => g z - f z
  have hsum_gen : ∀ zs : List α, (∀ z ∈ zs, f z ≤ g z) →
      (zs.map g).sum = (zs.map f).sum + (zs.map e).sum := by
    intro zs
    induction zs with
    | nil => intro _; simp
    | cons z zs ih =>
      intro hle
      have hz : f z + e z = g z := Nat.add_sub_of_le (hle z (by simp))
      have ih' := ih (fun w hw => hle w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons]
      rw [← hz, ih']
      omega
  have hsum := hsum_gen xs hfg
  have hxex : dx ≤ e x := by
    dsimp [e]
    omega
  have hyex : dy ≤ e y := by
    dsimp [e]
    omega
  have htwo : e x + e y ≤ (xs.map e).sum := map_sum_two_le e hne xs hx hy
  omega

theorem convex_growth_right (g : Nat → Nat)
    (conv : ∀ i, 2 * g (i+1) ≤ g i + g (i+2))
    {L U bound : Nat} (hLU : L ≤ U) (hU : U ≤ bound)
    (minIff : ∀ r, r ≤ bound → ((∀ t, t ≤ bound → g r ≤ g t) ↔ L ≤ r ∧ r ≤ U))
    {r : Nat} (hUr : U ≤ r) (hr : r ≤ bound) :
    g U + (r - U) ≤ g r := by
  have hUmin : ∀ t, t ≤ bound → g U ≤ g t :=
    (minIff U hU).mpr ⟨hLU, Nat.le_refl _⟩
  by_cases same : r = U
  · rw [same]; simp
  have hbase : g U + 1 ≤ g (U+1) := by
    have hb : U+1 ≤ bound := by omega
    have hle : g U ≤ g (U+1) := hUmin (U+1) hb
    apply Classical.byContradiction
    intro hnot
    have heq : g (U+1) = g U := by omega
    have all : ∀ t, t ≤ bound → g (U+1) ≤ g t := by
      intro t ht; rw [heq]; exact hUmin t ht
    have ex := (minIff (U+1) hb).mp all
    omega
  have hstep : ∀ d, U + d < r → g (U+d) + 1 ≤ g (U+d+1) := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ih =>
      intro hlt
      have hprev := ih (by omega)
      have hc := conv (U+d)
      change g (U+d+1) + 1 ≤ g (U+d+2)
      omega
  have hsum : ∀ d, U + d ≤ r → g U + d ≤ g (U+d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have hprev := ih (by omega)
      have hs := hstep d (by omega)
      change g U + (d+1) ≤ g (U+d+1)
      omega
  have h := hsum (r-U) (by omega)
  rwa [Nat.add_sub_of_le hUr] at h

theorem convex_growth_left (g : Nat → Nat)
    (conv : ∀ i, 2 * g (i+1) ≤ g i + g (i+2))
    {L U bound : Nat} (hLU : L ≤ U) (hL : L ≤ bound)
    (minIff : ∀ r, r ≤ bound → ((∀ t, t ≤ bound → g r ≤ g t) ↔ L ≤ r ∧ r ≤ U))
    {r : Nat} (hrL : r ≤ L) :
    g L + (L - r) ≤ g r := by
  have hLmin : ∀ t, t ≤ bound → g L ≤ g t :=
    (minIff L hL).mpr ⟨Nat.le_refl _, hLU⟩
  by_cases same : r = L
  · rw [same]; simp
  have hbase : g L + 1 ≤ g (L-1) := by
    have hb : L-1 ≤ bound := by omega
    have hle : g L ≤ g (L-1) := hLmin (L-1) hb
    apply Classical.byContradiction
    intro hnot
    have heq : g (L-1) = g L := by omega
    have all : ∀ t, t ≤ bound → g (L-1) ≤ g t := by
      intro t ht; rw [heq]; exact hLmin t ht
    have ex := (minIff (L-1) hb).mp all
    omega
  have hP : ∀ d, d < L → g (L-d) + 1 ≤ g (L-1-d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hc := conv (L-1-(d+1))
      have hidx1 : L-1-(d+1)+1 = L-1-d := by omega
      have hidx2 : L-1-(d+1)+2 = L-d := by omega
      rw [hidx1, hidx2] at hc
      have hA : L - (d+1) = L-1-d := by omega
      rw [hA]
      change g (L-1-d) + 1 ≤ g (L-1-(d+1))
      omega
  have hsum : ∀ d, d ≤ L-r → g L + d ≤ g (L-d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hs := hP d (by omega)
      have hidx : L-(d+1) = L-1-d := by omega
      rw [hidx]
      change g L + (d+1) ≤ g (L-1-d)
      omega
  have h := hsum (L-r) (by omega)
  rwa [Nat.sub_sub_self hrL] at h

theorem capFirst_le_capLast (a b : List Nat) (scale : Nat) (c : Nat × Nat) :
    capFirst a b scale c ≤ capLast a b scale c := by
  have h := (isMin_iff_bounds a b scale c (capLast_le_scale a b scale c)).mp
    (capLast_min a b scale c)
  exact h.1

theorem capCost_min_iff (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r : Nat} (hr : r ≤ scale) :
    ((∀ t, t ≤ scale → capCost a b scale c r ≤ capCost a b scale c t) ↔
      capFirst a b scale c ≤ r ∧ r ≤ capLast a b scale c) := by
  constructor
  · intro h
    have eq : capCost a b scale c r = mixedBudget a b scale c.1 c.2 := by
      apply Nat.le_antisymm
      · exact h (bestMixedRate a b scale c.1 c.2)
          (bestMixedRate_le_scale a b scale c.1 c.2)
      · exact capCost_ge_budget a b scale c r
    exact (isMin_iff_bounds a b scale c hr).mp eq
  · intro bounds t ht
    have hmin : IsBudgetMin a b scale c r :=
      (isMin_iff_bounds a b scale c hr).mpr bounds
    rw [hmin]
    exact capCost_ge_budget a b scale c t

theorem capCost_growth_right (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r : Nat} (hUr : capLast a b scale c ≤ r) (hr : r ≤ scale) :
    mixedBudget a b scale c.1 c.2 + (r - capLast a b scale c) ≤
      capCost a b scale c r := by
  have hLU := capFirst_le_capLast a b scale c
  have hU := capLast_le_scale a b scale c
  have h := convex_growth_right (capCost a b scale c) (capCost_convex a b scale c)
    (L := capFirst a b scale c) (U := capLast a b scale c) (bound := scale)
    hLU hU (fun x hx => capCost_min_iff a b scale c hx) hUr hr
  have hmin : capCost a b scale c (capLast a b scale c) =
      mixedBudget a b scale c.1 c.2 := capLast_min a b scale c
  rwa [hmin] at h

theorem capCost_growth_left (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r : Nat} (hrL : r ≤ capFirst a b scale c) :
    mixedBudget a b scale c.1 c.2 + (capFirst a b scale c - r) ≤
      capCost a b scale c r := by
  have hLU := capFirst_le_capLast a b scale c
  have hL := capFirst_le_scale a b scale c
  have h := convex_growth_left (capCost a b scale c) (capCost_convex a b scale c)
    (L := capFirst a b scale c) (U := capLast a b scale c) (bound := scale)
    hLU hL (fun x hx => capCost_min_iff a b scale c hx) hrL
  have hmin : capCost a b scale c (capFirst a b scale c) =
      mixedBudget a b scale c.1 c.2 := capFirst_min a b scale c
  rwa [hmin] at h

theorem mixedBudget_loss_ge_pair_gap (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) (cL cU : Nat × Nat)
    (hcL : cL ∈ caps) (hcU : cU ∈ caps) :
    (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum +
        (capFirst a b scale cL - capLast a b scale cU) ≤
      mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum := by
  let totalP := (caps.map Prod.fst).sum
  let totalM := (caps.map Prod.snd).sum
  let r0 := bestMixedRate a b scale totalP totalM
  have hr0 : r0 ≤ scale := bestMixedRate_le_scale a b scale totalP totalM
  have hcostSplit : ∀ xs : List (Nat × Nat),
      (xs.map (fun c => capCost a b scale c r0)).sum =
        capCost a b scale ((xs.map Prod.fst).sum, (xs.map Prod.snd).sum) r0 := by
    intro xs
    induction xs with
    | nil => simp [capCost]
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [capCost]
      rw [Nat.add_mul, Nat.add_mul]
      omega
  have hpool : mixedBudget a b scale totalP totalM =
      (caps.map (fun c => capCost a b scale c r0)).sum := by
    rw [hcostSplit caps]
    simp [mixedBudget, capCost, r0, totalP, totalM]
  have hfg : ∀ c ∈ caps, mixedBudget a b scale c.1 c.2 ≤ capCost a b scale c r0 := by
    intro c hc
    exact capCost_ge_budget a b scale c r0
  by_cases hgap : capFirst a b scale cL ≤ capLast a b scale cU
  · rw [Nat.sub_eq_zero_of_le hgap, Nat.add_zero]
    exact (mixedBudget_partition a b scale caps).1
  · have hlt : capLast a b scale cU < capFirst a b scale cL := by omega
    have hne : cL ≠ cU := by
      intro heq
      cases heq
      exact (Nat.not_lt_of_ge (capFirst_le_capLast a b scale cL)) hlt
    let L := capFirst a b scale cL
    let U := capLast a b scale cU
    have hLle : L ≤ scale := capFirst_le_scale a b scale cL
    have hUbound : capLast a b scale cL ≤ scale := capLast_le_scale a b scale cL
    have hLmin := capFirst_le_capLast a b scale cL
    by_cases h1 : r0 ≤ U
    · have hx := capCost_growth_left a b scale cL (r := r0) (by change r0 ≤ L; omega)
      have hyle : mixedBudget a b scale cU.1 cU.2 + 0 ≤ capCost a b scale cU r0 := by
        simpa using capCost_ge_budget a b scale cU r0
      have hxle : mixedBudget a b scale cL.1 cL.2 + (L-U) ≤ capCost a b scale cL r0 := by
        omega
      have hmain := map_sum_add_excesses_le
        (fun c => mixedBudget a b scale c.1 c.2) (fun c => capCost a b scale c r0)
        caps hfg hcL hcU hne (L-U) 0 hxle hyle
      rw [Nat.add_zero] at hmain
      have hp : mixedBudget a b scale totalP totalM =
          (caps.map (fun c => capCost a b scale c r0)).sum := hpool
      rw [← hp] at hmain
      exact hmain
    · have hUr0 : U ≤ r0 := by omega
      by_cases h2 : r0 ≤ L
      · have hx := capCost_growth_left a b scale cL (r := r0) h2
        have hy := capCost_growth_right a b scale cU (r := r0) hUr0 hr0
        have hxle : mixedBudget a b scale cL.1 cL.2 + (L-r0) ≤ capCost a b scale cL r0 := hx
        have hyle : mixedBudget a b scale cU.1 cU.2 + (r0-U) ≤ capCost a b scale cU r0 := by
          dsimp [U]
          exact hy
        have hmain := map_sum_add_excesses_le
          (fun c => mixedBudget a b scale c.1 c.2) (fun c => capCost a b scale c r0)
          caps hfg hcL hcU hne (L-r0) (r0-U) hxle hyle
        have hgapEq : (L-r0) + (r0-U) = L-U := by omega
        have hmain' : (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum + (L-U) ≤
            (caps.map (fun c => capCost a b scale c r0)).sum := by omega
        rw [← hpool] at hmain'
        exact hmain'
      · have hLr0 : L ≤ r0 := by omega
        have hy := capCost_growth_right a b scale cU (r := r0) hUr0 hr0
        have hxle : mixedBudget a b scale cL.1 cL.2 + 0 ≤ capCost a b scale cL r0 := by
          simpa using capCost_ge_budget a b scale cL r0
        have hyle : mixedBudget a b scale cU.1 cU.2 + (L-U) ≤ capCost a b scale cU r0 := by
          dsimp [L, U] at *
          omega
        have hmain := map_sum_add_excesses_le
          (fun c => mixedBudget a b scale c.1 c.2) (fun c => capCost a b scale c r0)
          caps hfg hcL hcU hne 0 (L-U) hxle hyle
        have hmain' : (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum + (L-U) ≤
            (caps.map (fun c => capCost a b scale c r0)).sum := by omega
        rw [← hpool] at hmain'
        exact hmain'

theorem mixedBudget_loss_ge_endpointGap (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) (cL cU : Nat × Nat)
    (hcL : cL ∈ caps) (hcU : cU ∈ caps)
    (_hLmax : ∀ c ∈ caps, capFirst a b scale c ≤ capFirst a b scale cL)
    (_hUmin : ∀ c ∈ caps, capLast a b scale cU ≤ capLast a b scale c) :
    (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum +
        (capFirst a b scale cL - capLast a b scale cU) ≤
      mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum :=
  mixedBudget_loss_ge_pair_gap a b scale caps cL cU hcL hcU

theorem mixedBudget_extreme_pair_exact_iff (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) (cL cU : Nat × Nat)
    (hcL : cL ∈ caps) (hcU : cU ∈ caps)
    (hLmax : ∀ c ∈ caps, capFirst a b scale c ≤ capFirst a b scale cL)
    (hUmin : ∀ c ∈ caps, capLast a b scale cU ≤ capLast a b scale c) :
    (mixedBudget a b scale (cL.1+cU.1) (cL.2+cU.2) =
        mixedBudget a b scale cL.1 cL.2 + mixedBudget a b scale cU.1 cU.2) ↔
      (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum =
        mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum := by
  constructor
  · intro pair
    let r := bestMixedRate a b scale (cL.1+cU.1) (cL.2+cU.2)
    have hr : r ≤ scale := bestMixedRate_le_scale a b scale (cL.1+cU.1) (cL.2+cU.2)
    have left : mixedBudget a b scale cL.1 cL.2 ≤ capCost a b scale cL r :=
      bestMixedRate_optimal a b scale cL.1 cL.2 r
    have right : mixedBudget a b scale cU.1 cU.2 ≤ capCost a b scale cU r :=
      bestMixedRate_optimal a b scale cU.1 cU.2 r
    have costSum : mixedBudget a b scale (cL.1+cU.1) (cL.2+cU.2) =
        capCost a b scale cL r + capCost a b scale cU r := by
      change (cL.2 + cU.2) * r + (cL.1 + cU.1) * mixedFee a b scale r =
        (cL.2 * r + cL.1 * mixedFee a b scale r) +
          (cU.2 * r + cU.1 * mixedFee a b scale r)
      rw [Nat.add_mul, Nat.add_mul]
      omega
    have htot : capCost a b scale cL r + capCost a b scale cU r =
        mixedBudget a b scale cL.1 cL.2 + mixedBudget a b scale cU.1 cU.2 := by
      rw [← costSum]
      exact pair
    have hLmin : IsBudgetMin a b scale cL r := by
      unfold IsBudgetMin
      omega
    have hUminr : IsBudgetMin a b scale cU r := by
      unfold IsBudgetMin
      omega
    have hLr : capFirst a b scale cL ≤ r :=
      ((isMin_iff_bounds a b scale cL hr).mp hLmin).1
    have hrU : r ≤ capLast a b scale cU :=
      ((isMin_iff_bounds a b scale cU hr).mp hUminr).2
    have LleU : capFirst a b scale cL ≤ capLast a b scale cU := Nat.le_trans hLr hrU
    have Lscale : capFirst a b scale cL ≤ scale := capFirst_le_scale a b scale cL
    have allTight : ∀ c ∈ caps, IsBudgetMin a b scale c
        (capFirst a b scale cL) := by
      intro c hc
      have lo := hLmax c hc
      have hi : capFirst a b scale cL ≤ capLast a b scale c :=
        Nat.le_trans LleU (hUmin c hc)
      exact (isMin_iff_bounds a b scale c Lscale).mpr ⟨lo, hi⟩
    exact mixedBudget_sum_tight a b scale caps (capFirst a b scale cL) allTight
  · intro global
    exact (pair_exact_iff_common a b scale cL cU).mpr
      (by
        have part := (mixedBudget_partition a b scale caps).2.mp global
        exact ⟨_, (part cL hcL).symm, (part cU hcU).symm⟩)

/-! ## Localization of the pooled minimizing rate -/

theorem map_sum_succ_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ z ∈ xs, g z + 1 ≤ f z) :
    (xs.map g).sum + xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have hz := h z (List.mem_cons_self)
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem z hw))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem capCost_sum (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) (r : Nat) :
    (caps.map (fun c => capCost a b scale c r)).sum =
      capCost a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) r := by
  induction caps with
  | nil => simp [capCost]
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [capCost]
    rw [Nat.add_mul, Nat.add_mul]
    omega

theorem convex_step_left (g : Nat → Nat)
    (conv : ∀ i, 2 * g (i+1) ≤ g i + g (i+2))
    {L U bound : Nat} (hLU : L ≤ U) (hL : L ≤ bound)
    (minIff : ∀ r, r ≤ bound → ((∀ t, t ≤ bound → g r ≤ g t) ↔ L ≤ r ∧ r ≤ U))
    {r : Nat} (hr : r + 1 ≤ L) : g (r+1) + 1 ≤ g r := by
  have hLmin : ∀ t, t ≤ bound → g L ≤ g t :=
    (minIff L hL).mpr ⟨Nat.le_refl _, hLU⟩
  have hpos : 0 < L := by omega
  have hbase : g L + 1 ≤ g (L-1) := by
    have hb : L-1 ≤ bound := by omega
    have hle : g L ≤ g (L-1) := hLmin (L-1) hb
    apply Classical.byContradiction
    intro hnot
    have heq : g (L-1) = g L := by omega
    have all : ∀ t, t ≤ bound → g (L-1) ≤ g t := by
      intro t ht; rw [heq]; exact hLmin t ht
    have ex := (minIff (L-1) hb).mp all
    omega
  have hP : ∀ d, d < L → g (L-d) + 1 ≤ g (L-1-d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hc := conv (L-1-(d+1))
      have hidx1 : L-1-(d+1)+1 = L-1-d := by omega
      have hidx2 : L-1-(d+1)+2 = L-d := by omega
      rw [hidx1, hidx2] at hc
      have hA : L-(d+1) = L-1-d := by omega
      rw [hA]
      change g (L-1-d) + 1 ≤ g (L-1-(d+1))
      omega
  have hd : L - (r+1) < L := by omega
  have h := hP (L-(r+1)) hd
  have h1 : L - (L-(r+1)) = r+1 := by omega
  have h2 : L - 1 - (L-(r+1)) = r := by omega
  rwa [h1, h2] at h

theorem convex_step_right (g : Nat → Nat)
    (conv : ∀ i, 2 * g (i+1) ≤ g i + g (i+2))
    {L U bound : Nat} (hLU : L ≤ U) (hU : U ≤ bound)
    (minIff : ∀ r, r ≤ bound → ((∀ t, t ≤ bound → g r ≤ g t) ↔ L ≤ r ∧ r ≤ U))
    {r : Nat} (hUr : U + 1 ≤ r) (hr : r ≤ bound) : g (r-1) + 1 ≤ g r := by
  have hUmin : ∀ t, t ≤ bound → g U ≤ g t :=
    (minIff U hU).mpr ⟨hLU, Nat.le_refl _⟩
  have hb1 : U+1 ≤ bound := by omega
  have hbase : g U + 1 ≤ g (U+1) := by
    have hle : g U ≤ g (U+1) := hUmin (U+1) hb1
    apply Classical.byContradiction
    intro hnot
    have heq : g (U+1) = g U := by omega
    have all : ∀ t, t ≤ bound → g (U+1) ≤ g t := by
      intro t ht; rw [heq]; exact hUmin t ht
    have ex := (minIff (U+1) hb1).mp all
    omega
  have hstep : ∀ d, U + 1 + d ≤ bound → g (U+d) + 1 ≤ g (U+1+d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hbase
    | succ d ih =>
      intro hb
      have hprev := ih (by omega)
      have hidx : U + 1 + d = U + d + 1 := by omega
      rw [hidx] at hprev
      have hc := conv (U+d)
      have h1 : U + (d+1) = U+d+1 := by omega
      have h2 : U + 1 + (d+1) = U+d+2 := by omega
      rw [h1, h2]
      omega
  have h := hstep (r-(U+1)) (by omega)
  have h1 : U + 1 + (r-(U+1)) = r := by omega
  have h2 : U + (r-(U+1)) = r-1 := by omega
  rwa [h1, h2] at h

theorem pooled_minimizers_between_extremes (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) (cMin cMax : Nat × Nat)
    (hcMin : cMin ∈ caps) (hcMax : cMax ∈ caps)
    (hMin : ∀ c ∈ caps, capFirst a b scale cMin ≤ capFirst a b scale c)
    (hMax : ∀ c ∈ caps, capLast a b scale c ≤ capLast a b scale cMax) :
    capFirst a b scale cMin ≤
        capFirst a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) ∧
      capLast a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) ≤
        capLast a b scale cMax := by
  have hpos : 0 < caps.length := by
    cases caps with
    | nil => cases hcMin
    | cons c cs => simp
  constructor
  · apply Nat.le_of_not_gt
    intro hlt
    let r := capFirst a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum)
    have hpool : capCost a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) r =
        mixedBudget a b scale (((caps.map Prod.fst).sum, (caps.map Prod.snd).sum).1)
          (((caps.map Prod.fst).sum, (caps.map Prod.snd).sum).2) :=
      capFirst_min a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum)
    have hstep : ∀ c ∈ caps, capCost a b scale c (r+1) + 1 ≤ capCost a b scale c r := by
      intro c hc
      have hLc : r + 1 ≤ capFirst a b scale c := by
        have := hMin c hc
        omega
      exact convex_step_left (capCost a b scale c) (capCost_convex a b scale c)
        (capFirst_le_capLast a b scale c) (capFirst_le_scale a b scale c)
        (fun x hx => capCost_min_iff a b scale c hx) hLc
    have sumineq := map_sum_succ_le (fun c => capCost a b scale c r)
      (fun c => capCost a b scale c (r+1)) caps hstep
    rw [capCost_sum a b scale caps (r+1), capCost_sum a b scale caps r] at sumineq
    have hmin : mixedBudget a b scale
        (((caps.map Prod.fst).sum, (caps.map Prod.snd).sum).1)
        (((caps.map Prod.fst).sum, (caps.map Prod.snd).sum).2) ≤
        capCost a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) (r+1) :=
      capCost_ge_budget a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) (r+1)
    rw [hpool] at sumineq
    omega
  · apply Nat.le_of_not_gt
    intro hlt
    let r := capLast a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum)
    have hpool : capCost a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) r =
        mixedBudget a b scale (((caps.map Prod.fst).sum, (caps.map Prod.snd).sum).1)
          (((caps.map Prod.fst).sum, (caps.map Prod.snd).sum).2) :=
      capLast_min a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum)
    have hrbound : r ≤ scale :=
      capLast_le_scale a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum)
    have hstep : ∀ c ∈ caps, capCost a b scale c (r-1) + 1 ≤ capCost a b scale c r := by
      intro c hc
      have hUc : capLast a b scale c + 1 ≤ r := by
        have := hMax c hc
        omega
      exact convex_step_right (capCost a b scale c) (capCost_convex a b scale c)
        (capFirst_le_capLast a b scale c) (capLast_le_scale a b scale c)
        (fun x hx => capCost_min_iff a b scale c hx) hUc hrbound
    have sumineq := map_sum_succ_le (fun c => capCost a b scale c r)
      (fun c => capCost a b scale c (r-1)) caps hstep
    rw [capCost_sum a b scale caps (r-1), capCost_sum a b scale caps r] at sumineq
    have hmin : mixedBudget a b scale
        (((caps.map Prod.fst).sum, (caps.map Prod.snd).sum).1)
        (((caps.map Prod.fst).sum, (caps.map Prod.snd).sum).2) ≤
        capCost a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) (r-1) :=
      capCost_ge_budget a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) (r-1)
    rw [hpool] at sumineq
    omega

/-- If all component minimizer intervals overlap, the pooled minimizer
interval is exactly their common intersection. -/
theorem pooled_minimizers_common_interval (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) (cMin cMax : Nat × Nat)
    (hcMin : cMin ∈ caps) (hcMax : cMax ∈ caps)
    (hMin : ∀ c ∈ caps, capFirst a b scale c ≤ capFirst a b scale cMin)
    (hMax : ∀ c ∈ caps, capLast a b scale cMax ≤ capLast a b scale c)
    (hcommon : capFirst a b scale cMin ≤ capLast a b scale cMax) :
    capFirst a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) =
        capFirst a b scale cMin ∧
      capLast a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) =
        capLast a b scale cMax := by
  let P := ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum)
  let L := capFirst a b scale cMin
  let U := capLast a b scale cMax
  have hUscale : U ≤ scale := capLast_le_scale a b scale cMax
  have hLscale : L ≤ scale := by
    have := capFirst_le_capLast a b scale cMin
    omega
  have sumCostEq : ∀ (xs : List (Nat × Nat)) (r : Nat),
      (∀ c ∈ xs, capCost a b scale c r = mixedBudget a b scale c.1 c.2) →
      (xs.map (fun c => capCost a b scale c r)).sum =
        (xs.map (fun c => mixedBudget a b scale c.1 c.2)).sum := by
    intro xs r hx
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hx c (by simp), ih (fun d hd => hx d (by simp [hd]))]
  have sumLE : ∀ (xs : List (Nat × Nat)) (f g : Nat × Nat → Nat),
      (∀ z ∈ xs, f z ≤ g z) → (xs.map f).sum ≤ (xs.map g).sum := by
    intro xs f g hle
    induction xs with
    | nil => simp
    | cons z zs ih =>
      have hz := hle z (by simp)
      have ht := ih (fun w hw => hle w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons]
      omega
  have sumLT : ∀ (xs : List (Nat × Nat)) (f g : Nat × Nat → Nat),
      (∀ z ∈ xs, f z ≤ g z) → (∃ z ∈ xs, f z < g z) →
      (xs.map f).sum < (xs.map g).sum := by
    intro xs f g hle hlt
    induction xs with
    | nil => rcases hlt with ⟨z, hz, _⟩; cases hz
    | cons w ws ih =>
      have hwle := hle w (by simp)
      have htaille : ∀ z ∈ ws, f z ≤ g z :=
        fun z hz => hle z (by simp [hz])
      rcases hlt with ⟨z, hz, hzlt⟩
      rcases List.mem_cons.mp hz with rfl | hzws
      · have htail := sumLE ws f g htaille
        simp only [List.map_cons, List.sum_cons]
        omega
      · have htail := ih htaille ⟨z, hzws, hzlt⟩
        simp only [List.map_cons, List.sum_cons]
        omega
  have commonMin (r : Nat) (hLr : L ≤ r) (hrU : r ≤ U) :
      IsBudgetMin a b scale P r := by
    have hrscale : r ≤ scale := by omega
    have hminc : ∀ c ∈ caps,
        capCost a b scale c r = mixedBudget a b scale c.1 c.2 := by
      intro c hc
      have hlo : capFirst a b scale c ≤ r := by
        have := hMin c hc
        omega
      have hhi : r ≤ capLast a b scale c := by
        have := hMax c hc
        omega
      exact (isMin_iff_bounds a b scale c hrscale).mpr ⟨hlo, hhi⟩
    have hsumEq := sumCostEq caps r hminc
    have hsumCost := capCost_sum a b scale caps r
    have hsep := (mixedBudget_partition a b scale caps).1
    have hlow := capCost_ge_budget a b scale P r
    dsimp [IsBudgetMin, P] at *
    omega
  have hLmin : IsBudgetMin a b scale P L :=
    commonMin L (Nat.le_refl _) hcommon
  have hUmin : IsBudgetMin a b scale P U :=
    commonMin U hcommon (Nat.le_refl _)
  have atL : ∀ c ∈ caps, capCost a b scale c L = mixedBudget a b scale c.1 c.2 := by
    intro c hc
    have hlo := hMin c hc
    have hhi := hMax c hc
    exact (isMin_iff_bounds a b scale c hLscale).mpr ⟨hlo, by omega⟩
  have hsumAtL := sumCostEq caps L atL
  have hsumCostL := capCost_sum a b scale caps L
  have hLmin' : capCost a b scale P L = mixedBudget a b scale P.1 P.2 := hLmin
  have hpoolEq : mixedBudget a b scale P.1 P.2 =
      (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum := by
    rw [← hLmin', ← hsumCostL]
    exact hsumAtL
  have nonMinLeft : ∀ r, r < L → ¬ IsBudgetMin a b scale P r := by
    intro r hr hmin
    have hrscale : r ≤ scale := by omega
    have hge : ∀ c ∈ caps,
        mixedBudget a b scale c.1 c.2 ≤ capCost a b scale c r :=
      fun c _ => capCost_ge_budget a b scale c r
    have hstrict : mixedBudget a b scale cMin.1 cMin.2 < capCost a b scale cMin r := by
      have hle := hge cMin hcMin
      have hne : capCost a b scale cMin r ≠ mixedBudget a b scale cMin.1 cMin.2 := by
        intro heq
        have his : IsBudgetMin a b scale cMin r := heq
        have hbound := capFirst_le_of_isMin a b scale cMin his hrscale
        omega
      omega
    have hstrictSum := sumLT caps (fun c => mixedBudget a b scale c.1 c.2)
      (fun c => capCost a b scale c r) hge ⟨cMin, hcMin, hstrict⟩
    have hsumCost := capCost_sum a b scale caps r
    dsimp [IsBudgetMin, P] at hmin hpoolEq hsumCost hstrictSum ⊢
    omega
  have nonMinRight : ∀ r, U < r → r ≤ scale → ¬ IsBudgetMin a b scale P r := by
    intro r hr hrscale hmin
    have hge : ∀ c ∈ caps,
        mixedBudget a b scale c.1 c.2 ≤ capCost a b scale c r :=
      fun c _ => capCost_ge_budget a b scale c r
    have hstrict : mixedBudget a b scale cMax.1 cMax.2 < capCost a b scale cMax r := by
      have hle := hge cMax hcMax
      have hne : capCost a b scale cMax r ≠ mixedBudget a b scale cMax.1 cMax.2 := by
        intro heq
        have his : IsBudgetMin a b scale cMax r := heq
        have hbound := le_capLast_of_isMin a b scale cMax his hrscale
        omega
      omega
    have hstrictSum := sumLT caps (fun c => mixedBudget a b scale c.1 c.2)
      (fun c => capCost a b scale c r) hge ⟨cMax, hcMax, hstrict⟩
    have hsumCost := capCost_sum a b scale caps r
    dsimp [IsBudgetMin, P] at hmin hpoolEq hsumCost hstrictSum ⊢
    omega
  have hleft1 : capFirst a b scale P ≤ L :=
    capFirst_le_of_isMin a b scale P hLmin hLscale
  have hleft2 : L ≤ capFirst a b scale P := by
    apply Nat.le_of_not_gt
    intro hlt
    exact nonMinLeft (capFirst a b scale P) hlt (capFirst_min a b scale P)
  have hright1 : U ≤ capLast a b scale P :=
    le_capLast_of_isMin a b scale P hUmin hUscale
  have hright2 : capLast a b scale P ≤ U := by
    apply Nat.le_of_not_gt
    intro hlt
    exact nonMinRight (capLast a b scale P) hlt
      (capLast_le_scale a b scale P) (capLast_min a b scale P)
  exact ⟨Nat.le_antisymm hleft1 hleft2, Nat.le_antisymm hright2 hright1⟩

/-! ## Crossed component minimizer intervals -/

theorem map_sum_le {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ z ∈ xs, f z ≤ g z) →
      (xs.map f).sum ≤ (xs.map g).sum := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons z zs ih =>
    intro h
    have hz := h z (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem map_sum_lt_of_le_strict {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ z ∈ xs, f z ≤ g z) →
      (∃ z ∈ xs, f z < g z) →
      (xs.map f).sum < (xs.map g).sum := by
  intro xs
  induction xs with
  | nil =>
    intro _ hlt
    rcases hlt with ⟨z, hz, _⟩
    cases hz
  | cons w ws ih =>
    intro hle hlt
    have hw := hle w (by simp)
    have htaille : ∀ z ∈ ws, f z ≤ g z :=
      fun z hz => hle z (by simp [hz])
    rcases hlt with ⟨z, hz, hzlt⟩
    rcases List.mem_cons.mp hz with rfl | hzws
    · have htail := map_sum_le f g ws htaille
      simp only [List.map_cons, List.sum_cons]
      omega
    · have htail := ih htaille ⟨z, hzws, hzlt⟩
      simp only [List.map_cons, List.sum_cons]
      omega

theorem capCost_step_right_le (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r : Nat} (hr : r < capLast a b scale c) :
    capCost a b scale c (r + 1) ≤ capCost a b scale c r := by
  have hUscale := capLast_le_scale a b scale c
  have hrscale : r ≤ scale := by omega
  by_cases hL : r + 1 ≤ capFirst a b scale c
  · have h := convex_step_left (capCost a b scale c) (capCost_convex a b scale c)
      (capFirst_le_capLast a b scale c) (capFirst_le_scale a b scale c)
      (fun x hx => capCost_min_iff a b scale c hx) hL
    omega
  · have hLr : capFirst a b scale c ≤ r := by omega
    have hminr : IsBudgetMin a b scale c r :=
      (isMin_iff_bounds a b scale c hrscale).mpr ⟨hLr, Nat.le_of_lt hr⟩
    have hminr1 : IsBudgetMin a b scale c (r + 1) :=
      (isMin_iff_bounds a b scale c (by omega)).mpr ⟨by omega, by omega⟩
    unfold IsBudgetMin at hminr hminr1
    omega

theorem capCost_step_left_le (a b : List Nat) (scale : Nat) (c : Nat × Nat)
    {r : Nat} (hL : capFirst a b scale c < r) (hrscale : r ≤ scale) :
    capCost a b scale c (r - 1) ≤ capCost a b scale c r := by
  have hLscale := capFirst_le_scale a b scale c
  by_cases hU : capLast a b scale c + 1 ≤ r
  · have h := convex_step_right (capCost a b scale c) (capCost_convex a b scale c)
      (capFirst_le_capLast a b scale c) (capLast_le_scale a b scale c)
      (fun x hx => capCost_min_iff a b scale c hx) hU hrscale
    omega
  · have hrU : r ≤ capLast a b scale c := by omega
    have hminr : IsBudgetMin a b scale c r :=
      (isMin_iff_bounds a b scale c hrscale).mpr ⟨Nat.le_of_lt hL, hrU⟩
    have hminrm1 : IsBudgetMin a b scale c (r - 1) :=
      (isMin_iff_bounds a b scale c (by omega)).mpr ⟨by omega, by omega⟩
    unfold IsBudgetMin at hminr hminrm1
    omega

/-- When the extreme component intervals are crossed, every pooled
minimizer lies between the smallest last minimizer and the largest
first minimizer. -/
theorem pooled_minimizers_between_crossed_extremes (a b : List Nat)
    (scale : Nat) (caps : List (Nat × Nat)) (cL cU : Nat × Nat)
    (hcL : cL ∈ caps) (hcU : cU ∈ caps)
    (hLmax : ∀ c ∈ caps, capFirst a b scale c ≤ capFirst a b scale cL)
    (hUmin : ∀ c ∈ caps, capLast a b scale cU ≤ capLast a b scale c)
    (hcross : capLast a b scale cU ≤ capFirst a b scale cL) :
    capLast a b scale cU ≤
        capFirst a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) ∧
      capLast a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) ≤
        capFirst a b scale cL := by
  let P := ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum)
  constructor
  · apply Nat.le_of_not_gt
    intro hlt
    let r := capFirst a b scale P
    have hltU : r < capLast a b scale cU := by simpa [P, r] using hlt
    have hrmin : IsBudgetMin a b scale P r := capFirst_min a b scale P
    have hle : ∀ c ∈ caps,
        capCost a b scale c (r + 1) ≤ capCost a b scale c r := by
      intro c hc
      exact capCost_step_right_le a b scale c (by
        have := hUmin c hc
        omega)
    have hstrict : ∃ c ∈ caps,
        capCost a b scale c (r + 1) < capCost a b scale c r := by
      refine ⟨cL, hcL, ?_⟩
      have hstep := convex_step_left (capCost a b scale cL)
        (capCost_convex a b scale cL) (capFirst_le_capLast a b scale cL)
        (capFirst_le_scale a b scale cL)
        (fun x hx => capCost_min_iff a b scale cL hx) (r := r) (by omega)
      omega
    have sumineq := map_sum_lt_of_le_strict
      (fun c => capCost a b scale c (r + 1))
      (fun c => capCost a b scale c r) caps hle hstrict
    rw [capCost_sum a b scale caps (r + 1),
      capCost_sum a b scale caps r] at sumineq
    have hmin := capCost_ge_budget a b scale P (r + 1)
    have hpool : capCost a b scale P r = mixedBudget a b scale P.1 P.2 := hrmin
    dsimp [P] at sumineq hmin hpool ⊢
    omega
  · apply Nat.le_of_not_gt
    intro hlt
    let r := capLast a b scale P
    have hltL : capFirst a b scale cL < r := by simpa [P, r] using hlt
    have hrmin : IsBudgetMin a b scale P r := capLast_min a b scale P
    have hrscale : r ≤ scale := capLast_le_scale a b scale P
    have hle : ∀ c ∈ caps,
        capCost a b scale c (r - 1) ≤ capCost a b scale c r := by
      intro c hc
      exact capCost_step_left_le a b scale c (by
        have := hLmax c hc
        omega) hrscale
    have hstrict : ∃ c ∈ caps,
        capCost a b scale c (r - 1) < capCost a b scale c r := by
      refine ⟨cU, hcU, ?_⟩
      have hstep := convex_step_right (capCost a b scale cU)
        (capCost_convex a b scale cU) (capFirst_le_capLast a b scale cU)
        (capLast_le_scale a b scale cU)
        (fun x hx => capCost_min_iff a b scale cU hx) (r := r) (by omega) hrscale
      omega
    have sumineq := map_sum_lt_of_le_strict
      (fun c => capCost a b scale c (r - 1))
      (fun c => capCost a b scale c r) caps hle hstrict
    rw [capCost_sum a b scale caps (r - 1),
      capCost_sum a b scale caps r] at sumineq
    have hmin := capCost_ge_budget a b scale P (r - 1)
    have hpool : capCost a b scale P r = mixedBudget a b scale P.1 P.2 := hrmin
    dsimp [P] at sumineq hmin hpool ⊢
    omega

/-! ## Exact pooling from interval overlap -/

theorem capCost_pair_add (a b : List Nat) (scale : Nat)
    (c d : Nat × Nat) (r : Nat) :
    capCost a b scale (c.1 + d.1, c.2 + d.2) r =
      capCost a b scale c r + capCost a b scale d r := by
  unfold capCost
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem pair_exact_common_in_range (a b : List Nat) (scale : Nat)
    (c d : Nat × Nat) :
    mixedBudget a b scale (c.1 + d.1) (c.2 + d.2) =
        mixedBudget a b scale c.1 c.2 + mixedBudget a b scale d.1 d.2 ↔
      ∃ r, r ≤ scale ∧ IsBudgetMin a b scale c r ∧ IsBudgetMin a b scale d r := by
  constructor
  · intro h
    let P := (c.1 + d.1, c.2 + d.2)
    let r := bestMixedRate a b scale P.1 P.2
    have hrscale : r ≤ scale := bestMixedRate_le_scale a b scale P.1 P.2
    have htotal : mixedBudget a b scale P.1 P.2 = capCost a b scale P r := by
      unfold mixedBudget capCost
      rfl
    have hsum : capCost a b scale P r =
        capCost a b scale c r + capCost a b scale d r := by
      dsimp [P]
      exact capCost_pair_add a b scale c d r
    have hc := bestMixedRate_optimal a b scale c.1 c.2 r
    have hd := bestMixedRate_optimal a b scale d.1 d.2 r
    have hc' : mixedBudget a b scale c.1 c.2 ≤ capCost a b scale c r :=
      by simpa [mixedBudget, capCost] using hc
    have hd' : mixedBudget a b scale d.1 d.2 ≤ capCost a b scale d r :=
      by simpa [mixedBudget, capCost] using hd
    have htot : mixedBudget a b scale c.1 c.2 +
        mixedBudget a b scale d.1 d.2 = capCost a b scale c r + capCost a b scale d r :=
      by
      rw [← h, htotal, hsum]
    have hcmin : IsBudgetMin a b scale c r := by
      unfold IsBudgetMin
      omega
    have hdmin : IsBudgetMin a b scale d r := by
      unfold IsBudgetMin
      omega
    exact ⟨r, hrscale, hcmin, hdmin⟩
  · rintro ⟨r, hrscale, hc, hd⟩
    have hpareq : capCost a b scale (c.1 + d.1, c.2 + d.2) r =
        mixedBudget a b scale c.1 c.2 + mixedBudget a b scale d.1 d.2 := by
      rw [capCost_pair_add]
      unfold IsBudgetMin at hc hd
      omega
    have hupper : mixedBudget a b scale (c.1 + d.1) (c.2 + d.2) ≤
        mixedBudget a b scale c.1 c.2 + mixedBudget a b scale d.1 d.2 := by
      rw [← hpareq]
      exact capCost_ge_budget a b scale (c.1 + d.1, c.2 + d.2) r
    have hlower := (mixedBudget_split a b scale c.1 d.1 c.2 d.2).1
    omega

theorem pair_exact_iff_overlap (a b : List Nat) (scale : Nat)
    (c d : Nat × Nat) :
    mixedBudget a b scale (c.1 + d.1) (c.2 + d.2) =
        mixedBudget a b scale c.1 c.2 + mixedBudget a b scale d.1 d.2 ↔
      capFirst a b scale c ≤ capLast a b scale d ∧
        capFirst a b scale d ≤ capLast a b scale c := by
  rw [pair_exact_common_in_range]
  constructor
  · rintro ⟨r, hrscale, hc, hd⟩
    have bc := (isMin_iff_bounds a b scale c hrscale).mp hc
    have bd := (isMin_iff_bounds a b scale d hrscale).mp hd
    exact ⟨Nat.le_trans bc.1 bd.2, Nat.le_trans bd.1 bc.2⟩
  · intro h
    rcases Nat.le_total (capFirst a b scale c) (capFirst a b scale d) with hcd | hdc
    · let r := capFirst a b scale d
      have hrscale : r ≤ scale := capFirst_le_scale a b scale d
      have hcmin : IsBudgetMin a b scale c r :=
        (isMin_iff_bounds a b scale c hrscale).mpr ⟨hcd, h.2⟩
      have hdmin : IsBudgetMin a b scale d r :=
        (isMin_iff_bounds a b scale d hrscale).mpr ⟨Nat.le_refl _, capFirst_le_capLast a b scale d⟩
      exact ⟨r, hrscale, hcmin, hdmin⟩
    · let r := capFirst a b scale c
      have hrscale : r ≤ scale := capFirst_le_scale a b scale c
      have hcmin : IsBudgetMin a b scale c r :=
        (isMin_iff_bounds a b scale c hrscale).mpr ⟨Nat.le_refl _, capFirst_le_capLast a b scale c⟩
      have hdmin : IsBudgetMin a b scale d r :=
        (isMin_iff_bounds a b scale d hrscale).mpr ⟨hdc, h.1⟩
      exact ⟨r, hrscale, hcmin, hdmin⟩

theorem mixedBudget_exact_iff_common_interval (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) :
    (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum =
        mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum ↔
      ∀ c ∈ caps, ∀ d ∈ caps,
        capFirst a b scale c ≤ capLast a b scale d := by
  constructor
  · intro h c hc d hd
    have pairall := (mixedBudget_pairwise_exact_iff a b scale caps).mpr h
    exact (pair_exact_iff_overlap a b scale c d).mp (pairall c hc d hd) |>.1
  · intro h
    apply (mixedBudget_pairwise_exact_iff a b scale caps).mp
    intro c hc d hd
    exact (pair_exact_iff_overlap a b scale c d).mpr ⟨h c hc d hd, h d hd c hc⟩

theorem mixedBudget_strict_iff_crossed (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) :
    (caps.map (fun c => mixedBudget a b scale c.1 c.2)).sum <
        mixedBudget a b scale (caps.map Prod.fst).sum (caps.map Prod.snd).sum ↔
      ∃ c ∈ caps, ∃ d ∈ caps,
        capLast a b scale d < capFirst a b scale c := by
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hno
    have hall : ∀ c ∈ caps, ∀ d ∈ caps,
        capFirst a b scale c ≤ capLast a b scale d := by
      intro c hc d hd
      apply Nat.le_of_not_gt
      intro hltcd
      exact hno ⟨c, hc, d, hd, hltcd⟩
    have heq := (mixedBudget_exact_iff_common_interval a b scale caps).mpr hall
    omega
  · rintro ⟨c, hc, d, hd, hdc⟩
    have hle := (mixedBudget_partition a b scale caps).1
    apply Nat.lt_of_le_of_ne hle
    intro heq
    have hall := (mixedBudget_exact_iff_common_interval a b scale caps).mp heq
    have := hall c hc d hd
    omega

/-- When the two extreme minimizer intervals touch, the pooled budget has
a single minimizer, namely the touching point. -/
theorem pooled_minimizers_touch_singleton (a b : List Nat) (scale : Nat)
    (caps : List (Nat × Nat)) (cMin cMax : Nat × Nat)
    (hcMin : cMin ∈ caps) (hcMax : cMax ∈ caps)
    (hMin : ∀ c ∈ caps, capFirst a b scale c ≤ capFirst a b scale cMin)
    (hMax : ∀ c ∈ caps, capLast a b scale cMax ≤ capLast a b scale c)
    (htouch : capLast a b scale cMax = capFirst a b scale cMin) :
    capFirst a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) =
        capLast a b scale cMax ∧
      capLast a b scale ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum) =
        capLast a b scale cMax ∧
      (∀ r, r ≤ scale →
        (IsBudgetMin a b scale ((caps.map Prod.fst).sum,
            (caps.map Prod.snd).sum) r ↔
          r = capLast a b scale cMax)) := by
  let P := ((caps.map Prod.fst).sum, (caps.map Prod.snd).sum)
  have hcommon : capFirst a b scale cMin ≤ capLast a b scale cMax := by omega
  have h := pooled_minimizers_common_interval a b scale caps cMin cMax
    hcMin hcMax hMin hMax hcommon
  have hfirst : capFirst a b scale P = capLast a b scale cMax := by
    rw [h.1, ← htouch]
  have hlast : capLast a b scale P = capLast a b scale cMax := h.2
  refine ⟨hfirst, hlast, ?_⟩
  intro r hr
  constructor
  · intro hmin
    have bd := (isMin_iff_bounds a b scale P hr).mp hmin
    have left := bd.1
    have right := bd.2
    rw [hfirst] at left
    rw [hlast] at right
    exact Nat.le_antisymm right left
  · intro heq
    rw [heq, ← hfirst]
    exact capFirst_min a b scale P

end Branch
end DepthTwo
