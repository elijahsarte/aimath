import Obstruction

namespace Pebbling.Token.Graph.Obstruction

/-- Vertices in S may hold one uncharged pebble. -/
def discounted (w : Nat → Nat) (S : List Nat) : Weight := fun x n =>
  w x * (n - if x ∈ S then 1 else 0)

theorem discountedCost {w : Nat → Nat} {S : List Nat} {x y : Nat}
    (edge : w y ≤ w x * (if x ∈ S then 1 else 2)) (i j : Nat) :
    discounted w S x i + discounted w S y (j+1) ≤
    discounted w S x (i+2) + discounted w S y j := by
  have gain : discounted w S y (j+1) ≤ discounted w S y j + w y := by
    unfold discounted
    rw [← Nat.mul_succ]
    apply Nat.mul_le_mul_left
    omega
  have loss : discounted w S x i + w y ≤ discounted w S x (i+2) := by
    apply Nat.le_trans (Nat.add_le_add_left edge _)
    unfold discounted
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    split <;> omega
  omega

private theorem uniform (L : List Nat) (f : Nat → Nat) (n : Nat)
    (h : ∀ i ∈ L, f i = n) : (L.map f).sum = L.length*n := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,h i (by simp),ih (by grind),List.length_cons,
      Nat.succ_mul,Nat.add_comm]

/-- Stack one short of the target cost and retain every discounted singleton. -/
theorem stack {adj : Nat → Nat → Prop} {r c : Nat} {S D : List Nat}
    (u : (r::c::(S ++ D)).Nodup)
    (closed : ∀ x y, adj x y → x ∈ r::c::(S ++ D) ∧ y ∈ r::c::(S ++ D))
    (w : Nat → Nat) (base : w c = 1)
    (edges : ∀ x y, adj x y → w y ≤ w x * (if x ∈ S then 1 else 2))
    (q : Nat) (pos : 0 < w r * q) :
    ∃ a : Board, a r = 0 ∧ (∀ i, i ∉ r::c::(S ++ D) → a i = 0) ∧
      total (r::c::(S ++ D)) (fun _ n => n) a + 1 = w r * q + S.length ∧
      ∀ b, Reach adj a b → b r < q := by
  have facts := u
  simp [List.nodup_cons,List.nodup_append] at facts
  have rc : r ≠ c := by grind
  have rs : r ∉ S := by grind
  have cs : c ∉ S := by grind
  let a : Board := fun i => if i = c then w r * q - 1 else if i ∈ S then 1 else 0
  have ar : a r = 0 := by simp [a,rc,rs]
  have ac : a c = w r * q - 1 := by simp [a]
  have one : ∀ i ∈ S, a i = 1 := by intro i hi; simp [a,hi,show i ≠ c by grind]
  have zero : ∀ i ∈ D, a i = 0 := by intro i hi; simp [a]; grind
  refine ⟨a,ar,by intro i hi; simp [a]; grind,?_,?_⟩
  · simp only [total,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      ar,ac,uniform S a 1 one,uniform D a 0 zero,Nat.mul_one,Nat.mul_zero]
    omega
  · intro b p
    have z := monotone u closed (discounted w S)
      (fun x y h => discountedCost (edges x y h)) p
    have free := uniform (S ++ D) (fun i => discounted w S i (a i)) 0 (by
      intro i hi
      rcases List.mem_append.mp hi with s|d
      · simp [discounted,s,one i s]
      · simp [discounted,zero i d])
    simp only [total,List.map_cons,List.sum_cons,ar,ac,free,Nat.mul_zero] at z
    simp [discounted,rs,cs,base] at z
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left (w r) h
    omega

/-- The exponent counts departures from vertices without a singleton. -/
inductive Walk (adj : Nat → Nat → Prop) (S : List Nat) : Nat → Nat → Nat → Prop
  | start (x) : Walk adj S x x 0
  | step {x y z d} : Walk adj S x y d → adj y z →
      Walk adj S x z (d + if y ∈ S then 0 else 1)

theorem walkBound {adj : Nat → Nat → Prop} {S : List Nat} {c r d : Nat}
    (w : Nat → Nat) (base : w c = 1)
    (edges : ∀ x y, adj x y → w y ≤ w x * (if x ∈ S then 1 else 2))
    (p : Walk adj S c r d) : w r ≤ 2^d := by
  induction p with
  | start => simp [base]
  | @step y z d _ e ih =>
    apply Nat.le_trans (edges y z e)
    rw [Nat.pow_add]
    apply Nat.mul_le_mul ih
    split <;> simp

theorem levelCost {S : List Nat} (level : Nat → Nat) (x y : Nat)
    (h : level y ≤ level x + if x ∈ S then 0 else 1) :
    2 ^ level y ≤ 2 ^ level x * (if x ∈ S then 1 else 2) := by
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [Nat.pow_add]
  split <;> simp

/-- Either the cap is reached or a walk witnesses the minimum. -/
private theorem minimumOrCap (P : Nat → Prop) (k : Nat) :
    ∃ m, m ≤ k ∧ (m = k ∨ P m) ∧ ∀ n, P n → m ≤ n := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m,h,e,b⟩ := ih
    by_cases p : P m
    · exact ⟨m, by omega, .inr p, b⟩
    · have := e.resolve_right p
      refine ⟨k+1, Nat.le_refl _, .inl rfl, ?_⟩
      intro n pn
      have := b n pn
      have : m ≠ n := by intro eq; exact p (eq.symm ▸ pn)
      omega

/-- A walk cost floor is equivalent to feasible levels, even with zero cycles. -/
theorem levelDual {adj : Nat → Nat → Prop} {S : List Nat} {c r k : Nat} :
    (∀ d, Walk adj S c r d → k ≤ d) ↔
    ∃ l : Nat → Nat, l c = 0 ∧ l r = k ∧ (∀ x, l x ≤ k) ∧
      ∀ x y, adj x y → l y ≤ l x + if x ∈ S then 0 else 1 := by
  constructor
  · intro floor
    have ex := fun x => minimumOrCap (Walk adj S c x) k
    let l := fun x => Classical.choose (ex x)
    have spec : ∀ x, l x ≤ k ∧ (l x = k ∨ Walk adj S c x (l x)) ∧
        ∀ n, Walk adj S c x n → l x ≤ n := fun x => Classical.choose_spec (ex x)
    refine ⟨l, Nat.eq_zero_of_le_zero ((spec c).2.2 0 (.start c)), ?_,
      fun x => (spec x).1, ?_⟩
    · rcases (spec r).2.1 with h|p
      · exact h
      · exact Nat.le_antisymm (spec r).1 (floor _ p)
    · intro x y e
      rcases (spec x).2.1 with h|p
      · have := (spec y).1
        omega
      · exact (spec y).2.2 _ (.step p e)
  · rintro ⟨l,hc,hr,_,edges⟩ d p
    suffices ∀ x n, Walk adj S c x n → l x ≤ n by
      rw [← hr]
      exact this r d p
    intro x n walk
    induction walk with
    | start => exact Nat.le_of_eq hc
    | step _ e ih => exact Nat.le_trans (edges _ _ e) (Nat.add_le_add_right ih _)

/-- Exact threshold test for the entire discounted weight family. -/
theorem weightDual {adj : Nat → Nat → Prop} {S : List Nat} {c r k : Nat} :
    (∀ d, Walk adj S c r d → k ≤ d) ↔
    ∃ w : Nat → Nat, w c = 1 ∧ w r = 2^k ∧
      ∀ x y, adj x y → w y ≤ w x * (if x ∈ S then 1 else 2) := by
  constructor
  · intro h
    obtain ⟨l,hc,hr,_,edges⟩ := levelDual.mp h
    exact ⟨fun x => 2 ^ l x, by simp [hc], by simp [hr],
      fun x y e => levelCost l x y (edges x y e)⟩
  · rintro ⟨w,hc,hr,edges⟩ d p
    have b := walkBound w hc edges p
    rw [hr] at b
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b


/-- A binary departure charge may be shared by every outgoing edge. -/
structure Pricing (adj : Nat → Nat → Prop) (c r k : Nat) where
  level : Nat → Nat
  fee : Nat → Nat
  base : level c = 0
  target : level r = k
  binary : ∀ x, fee x ≤ 1
  edge : ∀ x y, adj x y → level y ≤ level x + fee x

namespace Pricing

variable {adj : Nat → Nat → Prop} {c r i j : Nat}

def cost (p : Pricing adj c r i) (xs : List Nat) := (xs.map p.fee).sum

/-- Round both the level and the top of its allowed outgoing interval. -/
def blend (p : Pricing adj c r i) (q : Pricing adj c r j)
    (b : Nat) (hb : b ≤ 1) : Pricing adj c r ((i+j+b)/2) where
  level x := (p.level x + q.level x + b)/2
  fee x := (p.level x + q.level x + b + p.fee x + q.fee x)/2 -
    (p.level x + q.level x + b)/2
  base := by rw [p.base,q.base]; omega
  target := by rw [p.target,q.target]
  binary x := by
    have := p.binary x
    have := q.binary x
    omega
  edge x y e := by
    have := p.edge x y e
    have := q.edge x y e
    omega

theorem conserve (p : Pricing adj c r i) (q : Pricing adj c r j) (xs : List Nat) :
    (blend p q 0 (by decide)).cost xs + (blend p q 1 (by decide)).cost xs =
      p.cost xs + q.cost xs := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    simp only [cost,List.map_cons,List.sum_cons,blend] at *
    omega

def Optimal (p : Pricing adj c r i) (xs : List Nat) :=
  ∀ q : Pricing adj c r i, p.cost xs ≤ q.cost xs

/-- The minimum charge is discretely convex for each fixed source. -/
theorem convex (p : Pricing adj c r i) (m : Pricing adj c r (i+1))
    (q : Pricing adj c r (i+2)) (xs : List Nat) (opt : m.Optimal xs) :
    2*m.cost xs ≤ p.cost xs + q.cost xs := by
  have lower : ∀ k, k = i+1 → ∀ a : Pricing adj c r k, m.cost xs ≤ a.cost xs := by
    rintro _ rfl
    exact opt
  rw [← conserve p q xs]
  have := lower _ (by omega) (blend p q 0 (by decide))
  have := lower _ (by omega) (blend p q 1 (by decide))
  omega

def free (p : Pricing adj c r i) (xs : List Nat) := xs.filter fun x => p.fee x == 0

theorem count (p : Pricing adj c r i) (xs : List Nat) :
    p.cost xs + (p.free xs).length = xs.length := by
  induction xs with
  | nil => simp [cost,free]
  | cons x xs ih =>
    have := p.binary x
    simp only [free,cost,List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,
      beq_iff_eq] at *
    split <;> first | omega | rw [List.length_cons]; omega

theorem sound (p : Pricing adj c r i) (xs : List Nat) :
    ∀ d, Walk adj (p.free xs) c r d → i ≤ d := by
  apply levelDual.mpr
  refine ⟨fun x => min (p.level x) i, by simp [p.base], by simp [p.target],
    fun x => Nat.min_le_right _ _, ?_⟩
  intro x y e
  dsimp only
  have := p.edge x y e
  split
  next h =>
    simp [free] at h
    omega
  next =>
    have := p.binary x
    omega

/-- Each feasible subset of the interior list is recovered exactly. -/
theorem complete {xs S : List Nat} (sub : ∀ x ∈ S, x ∈ xs)
    (floor : ∀ d, Walk adj S c r d → i ≤ d) :
    ∃ p : Pricing adj c r i, ∀ x, x ∈ p.free xs ↔ x ∈ S := by
  obtain ⟨l,hc,hr,_,edges⟩ := levelDual.mp floor
  refine ⟨⟨l,fun x => if x ∈ S then 0 else 1,hc,hr,by intro x; split <;> decide,edges⟩, ?_⟩
  intro x
  simp [free]
  grind

/-- Extrapolate the first difference on any feasible prefix. -/
theorem tangent (C : Nat → Nat) (n : Nat)
    (cv : ∀ t, t+2 ≤ n → 2*C (t+1) ≤ C t + C (t+2)) :
    n*C 1 ≤ C n + n*C 0 := by
  suffices ∀ k, k ≤ n → k*C 1 ≤ C k + k*C 0 ∧
      (k < n → C k + C 1 ≤ C (k+1) + C 0) from (this n (by omega)).1
  intro k
  induction k with
  | zero => simp [Nat.add_comm]
  | succ k ih =>
    intro h
    obtain ⟨a,b⟩ := ih (by omega)
    have := b (by omega)
    rw [Nat.succ_mul,Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro hn
    have hcv : 2*C (k+1) ≤ C k + C (k+1+1) := cv k hn
    omega

/-- A route to the root, recording exactly the departure vertices. -/
inductive Column (adj : Nat → Nat → Prop) (r : Nat) : Nat → List Nat → Prop
  | done : Column adj r r []
  | step {x y xs} : adj x y → Column adj r y xs → Column adj r x (x :: xs)

/-- A column entered at level at most b must pay at least i-b. -/
theorem columnCost (p : Pricing adj c r i) {x b : Nat} {xs : List Nat}
    (path : Column adj r x xs) (entry : p.level x ≤ b) :
    i - b ≤ p.cost xs := by
  suffices i ≤ p.level x + p.cost xs by omega
  clear entry
  induction path with
  | done => simp [p.target]
  | @step x y xs e _ ih =>
    have := p.edge x y e
    simp only [cost,List.map_cons,List.sum_cons] at *
    omega

/-- Each list contains the departures in one column. The concatenation
counts multiplicity, so applications use disjoint, simple columns. -/
def Bundle (p : Pricing adj c r i) (b : Nat) (cols : List (List Nat)) :=
  ∀ xs ∈ cols, ∃ x, Column adj r x xs ∧ p.level x ≤ b

theorem bundleCost (p : Pricing adj c r i) {b : Nat} {cols : List (List Nat)}
    (paths : p.Bundle b cols) :
    cols.length * (i-b) ≤ p.cost cols.flatten := by
  induction cols with
  | nil => simp
  | cons xs cols ih =>
    obtain ⟨x,path,entry⟩ := paths xs (by simp)
    have first := p.columnCost path entry
    have rest := ih (fun ys h => paths ys (by simp [h]))
    simp only [List.length_cons,Nat.succ_mul,List.flatten_cons,cost,
      List.map_append,List.sum_append] at *
    omega

/-- Include the source in the charge and omit the root. -/
theorem coneLower (p : Pricing adj c r i) {xs : List Nat}
    {near far : List (List Nat)} (direct : Column adj r c xs)
    (one : p.Bundle 1 near) (two : p.Bundle 2 far) :
    i + near.length * (i-1) + far.length * (i-2) ≤
      p.cost (xs ++ near.flatten ++ far.flatten) := by
  have a := p.columnCost direct (Nat.le_of_eq p.base)
  have b := p.bundleCost one
  have d := p.bundleCost two
  simp only [cost,List.map_append,List.sum_append] at *
  omega

/-- Truncated row plus column offset realizes a matching pricing. -/
def conePricing (adj : Nat → Nat → Prop) (c r k : Nat) (height : Nat → Nat)
    (start : height c = 0) (finish : k ≤ height r)
    (arc : ∀ x y, adj x y → height y ≤ height x + 1) : Pricing adj c r k where
  level x := min k (height x)
  fee x := if height x < k then 1 else 0
  base := by simp [start]
  target := Nat.min_eq_left finish
  binary := by intro x; split <;> decide
  edge := by
    intro x y e
    have := arc x y e
    split <;> omega

/-- Count the charged rows in a column of given offset. -/
theorem coneRows (h k offset : Nat) (fits : k ≤ h) :
    (((List.range h).filter fun t => decide (t + offset < k))).length =
      k - offset := by
  have eq : ((List.range h).filter fun t => decide (t + offset < k)) =
      List.range (k-offset) := by
    have bound : k-offset ≤ h := by omega
    clear fits
    induction h with
    | zero => simp [show k-offset = 0 by omega]
    | succ h ih =>
      rw [List.range_succ,List.filter_append]
      by_cases hk : k-offset ≤ h
      · rw [ih hk]
        simp [show ¬ h + offset < k by omega]
      have allRows : ((List.range h).filter fun t => decide (t + offset < k)) =
          List.range h := by
        apply List.filter_eq_self.mpr
        intro t ht
        simp only [List.mem_range] at ht
        simp only [decide_eq_true_eq]
        omega
      rw [allRows,show k-offset = h+1 by omega,List.range_succ]
      simp [show h + offset < k by omega]
  rw [eq,List.length_range]

theorem coneColumnCost (height row : Nat → Nat)
    (start : height c = 0) (finish : i ≤ height r)
    (arc : ∀ x y, adj x y → height y ≤ height x + 1)
    (h offset : Nat) (fits : i ≤ h)
    (coords : ∀ t < h, height (row t) = t + offset) :
    (conePricing adj c r i height start finish arc).cost
      ((List.range h).map row) = i - offset := by
  rw [← coneRows h i offset fits]
  suffices ∀ ts : List Nat, (∀ t ∈ ts, t < h) →
      (conePricing adj c r i height start finish arc).cost (ts.map row) =
      (ts.filter fun t => decide (t + offset < i)).length by
    exact this _ (by simp)
  intro ts
  induction ts with
  | nil => simp [cost]
  | cons t ts ih =>
    intro sub
    have tail := ih (fun x hx => sub x (by simp [hx]))
    have e := coords t (sub t (by simp))
    simp only [cost,conePricing,List.map_cons,List.sum_cons,List.filter_cons,
      decide_eq_true_eq,e] at *
    rw [tail]
    split <;> simp [Nat.add_comm]

/-- Moving a far column to the near group cannot reduce the charge. -/
theorem coneDegree (a b d k : Nat) (minimum : d ≤ a) :
    k + d*(k-1) + (a+b-d)*(k-2) ≤ k + a*(k-1) + b*(k-2) := by
  have mono := Nat.mul_le_mul_left (a-d) (show k-2 ≤ k-1 by omega)
  rw [show a+b-d = (a-d)+b by omega,Nat.add_mul]
  have eq : (a-d)*(k-1) + d*(k-1) = a*(k-1) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel minimum]
  omega


/-- Directed entry distances, capped at the threshold for missing routes. -/
def charge (k : Nat) (ds : List Nat) := (ds.map fun d => k-d).sum

theorem directedLower (p : Pricing adj c r i) (cols : List (Nat × List Nat))
    (routes : ∀ z ∈ cols, i ≤ z.1 ∨
      ∃ x, Column adj r x z.2 ∧ p.level x ≤ z.1) :
    charge i (cols.map Prod.fst) ≤ p.cost (cols.flatMap Prod.snd) := by
  induction cols with
  | nil => simp [charge,cost]
  | cons z zs ih =>
    have first : i-z.1 ≤ p.cost z.2 := by
      rcases routes z (by simp) with far | ⟨x,path,h⟩
      · omega
      · exact p.columnCost path h
    have tail := ih (fun y hy => routes y (by simp [hy]))
    simp only [charge,cost,List.flatMap_cons,List.map_cons,List.sum_cons,
      List.map_append,List.sum_append] at *
    omega

def ball (k : Nat) (ds : List Nat) :=
  (ds.filter fun d => decide (d ≤ k)).length

theorem chargeStep (k : Nat) (ds : List Nat) :
    charge (k+1) ds = charge k ds + ball k ds := by
  induction ds with
  | nil => simp [charge,ball]
  | cons d ds ih =>
    simp only [charge,ball,List.map_cons,List.sum_cons,List.filter_cons,
      decide_eq_true_eq] at *
    split <;> (try simp only [List.length_cons]) <;> omega

/-- An interior first maximizer must encounter a new distance shell. -/
theorem shellPeak (k q : Nat) (ds : List Nat)
    (rise : q*2^k + charge (k+1) ds < q*2^(k+1) + charge k ds)
    (stop : q*2^(k+2) + charge (k+1) ds ≤ q*2^(k+1) + charge (k+2) ds) :
    k+1 ∈ ds := by
  by_cases h : k+1 ∈ ds
  · exact h
  have same : ball (k+1) ds = ball k ds := by
    clear rise stop
    unfold ball
    congr 1
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.mem_cons,not_or] at h
      simp only [List.filter_cons,decide_eq_true_eq,ih h.2]
      have := h.1
      split <;> split <;> first | rfl | omega
  rw [chargeStep (k+1),same] at stop
  rw [chargeStep k] at rise stop
  simp only [Nat.pow_succ,← Nat.mul_assoc] at rise stop
  omega


end Pricing

end Pebbling.Token.Graph.Obstruction

namespace Pebbling.Token.Graph.Obstruction.Pricing

/-- Even a source with no other reachable columns pays k. -/
theorem isolatedBound (k : Nat) (ds : List Nat) :
    k ≤ charge k (0 :: ds) := by
  simp [charge]

/-- The complete outgoing neighborhood is the worst possible price. -/
theorem denseBound (h : Nat) (ds : List Nat) (pos : ∀ d ∈ ds, 1 ≤ d) :
    charge h (0 :: ds) ≤ h + ds.length * (h-1) := by
  induction ds with
  | nil => simp [charge]
  | cons d ds ih =>
    have hd := pos d (by simp)
    specialize ih (fun x hx => pos x (by simp [hx]))
    simp only [charge,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem denseExact (h m : Nat) :
    charge h (0 :: List.replicate m 1) = h + m * (h-1) := by
  induction m with
  | zero => simp [charge]
  | succ m ih =>
    simp only [List.replicate_succ,charge,List.map_cons,List.sum_cons,Nat.succ_mul] at *
    omega

/-- The ideal isolated-source score increases with the threshold. -/
theorem isolatedMono {q k j : Nat} (hq : 1 ≤ q) (le : k ≤ j) :
    q*2^k + j ≤ q*2^j + k := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rename_i j _
    have p : 0 < q*2^j := Nat.mul_pos hq (Nat.pow_pos (by decide))
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

/-- Exact uniform criterion. Even if the competing column has no exits,
the full height wins against every shorter threshold. Conversely the
dense column and isolated competitor force this very inequality. -/
theorem uniformEndpoint (q j m : Nat) (hq : 1 ≤ q) (hj : 1 ≤ j) :
    1 + m*j ≤ q*2^j ↔
    ∀ ds es : List Nat, ds.length ≤ m → (∀ d ∈ ds, 1 ≤ d) →
      ∀ k, 1 ≤ k → k ≤ j →
        q*2^k + charge (j+1) (0 :: ds) ≤ q*2^(j+1) + charge k (0 :: es) := by
  constructor
  · intro bound ds es size pos k _ le
    have a := denseBound (j+1) ds pos
    simp only [Nat.add_sub_cancel] at a
    have b := Nat.mul_le_mul_right j size
    have c := isolatedMono hq le
    have d := isolatedBound k es
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega
  · intro all
    have test := all (List.replicate m 1) [] (by simp)
      (by intro d hd; simp at hd; omega) j hj (Nat.le_refl _)
    rw [denseExact,Nat.pow_succ, ← Nat.mul_assoc] at test
    simp only [charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.sub_zero,Nat.add_sub_cancel] at test
    omega

end Pebbling.Token.Graph.Obstruction.Pricing
