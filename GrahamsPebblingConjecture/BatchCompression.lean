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

abbrev Pile := List Nat × Nat

/-- Tokens are already paired at the far layer. Each chooses one exit. -/
def Routes : List Pile → List Nat → Prop
  | [], z => z = []
  | (m,n)::ps, z => ∃ x y : List Nat, x ⊆ m ∧ x.length = n ∧
      Routes ps y ∧ z = x ++ y

def score (es : List Nat) (bg : Nat → Nat) (z : List Nat) :=
  (es.map fun i => (bg i + z.count i)/2).sum

def Can (es : List Nat) (bg : Nat → Nat) (ps : List Pile) (q : Nat) :=
  ∃ z, Routes ps z ∧ q ≤ score es bg z

private theorem duplicate (x : List Nat) (h : ¬ x.Nodup) :
    ∃ i, 2 ≤ x.count i := by
  induction x with
  | nil => simp at h
  | cons a x ih =>
    by_cases e : a ∈ x
    · exact ⟨a, by rw [List.count_cons_self]; have := List.count_pos_iff.mpr e; omega⟩
    obtain ⟨i,t⟩ := ih (by simpa [List.nodup_cons,e] using h)
    exact ⟨i, by rw [List.count_cons]; omega⟩

private theorem gain (es : List Nat) (bg : Nat → Nat) (x z : List Nat) (i : Nat)
    (nd : es.Nodup)
    (eq : ∀ j, z.count j = x.count j + if i = j then 2 else 0) :
    score es bg z = score es bg x + if i ∈ es then 1 else 0 := by
  unfold score
  induction es with
  | nil => simp
  | cons a es ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih hs,eq a,List.mem_cons]
    by_cases e : i = a
    · subst i; simp [ha]; omega
    · simp [e]; omega

private theorem step (es m : List Nat) (bg : Nat → Nat) (ps : List Pile)
    (nd : es.Nodup) (sub : m ⊆ es) (pos : 0 < m.length)
    (n q : Nat) (lt : m.length < n+2) :
    Can es bg ((m,n+2)::ps) (q+1) ↔ Can es bg ((m,n)::ps) q := by
  simp only [Can,Routes]
  constructor
  · rintro ⟨_,⟨x,y,s,l,r,rfl⟩,b⟩
    obtain ⟨i,t⟩ := duplicate x (fun h => by have := h.length_le_of_subset s; omega)
    have e : i ∈ x := List.count_pos_iff.mp (by omega)
    have f : i ∈ x.erase i := List.count_pos_iff.mp (by simp; omega)
    let w := (x.erase i).erase i
    refine ⟨w ++ y,⟨w,y,fun _ h => s (List.erase_subset (List.erase_subset h)),?_,r,rfl⟩,?_⟩
    · unfold w
      rw [List.length_erase_of_mem f,List.length_erase_of_mem e]; omega
    · have g := gain es bg (w ++ y) (x ++ y) i nd (by
        intro j
        unfold w
        by_cases a : i = j
        · subst j; simp; omega
        · simp [List.count_erase,a])
      rw [ite_eq_left (sub (s e))] at g
      omega
  · rintro ⟨_,⟨x,y,s,l,r,rfl⟩,b⟩
    cases m with
    | nil => simp at pos
    | cons i m =>
      refine ⟨(i::i::x) ++ y,⟨_,y,?_,by simp [l],r,rfl⟩,?_⟩
      · intro j h
        simp only [List.mem_cons] at h
        rcases h with a | a | a
        · simp [a]
        · simp [a]
        · exact s a
      · have g := gain es bg (x ++ y) ((i::i::x) ++ y) i nd (by
          intro j
          by_cases a : i = j <;> simp [a] <;> omega)
        rw [ite_eq_left (sub (by simp : i ∈ i::m))] at g
        omega

def credit (p : Pile) := (p.2 + 1 - p.1.length)/2
def reducePile (p : Pile) : Pile := (p.1, p.2 - 2*credit p)

private theorem chooseHead (es m : List Nat) (bg : Nat → Nat) (ps : List Pile)
    (n q : Nat) :
    Can es bg ((m,n)::ps) q ↔
    ∃ x : List Nat, x ⊆ m ∧ x.length = n ∧ Can es (fun i => bg i + x.count i) ps q := by
  simp only [Can,Routes,score,Nat.add_assoc]
  constructor
  · rintro ⟨_,⟨x,y,s,l,r,rfl⟩,b⟩
    exact ⟨x,s,l,y,r,by simpa [Nat.add_assoc] using b⟩
  · rintro ⟨x,s,l,y,r,b⟩
    exact ⟨_,⟨x,y,s,l,r,rfl⟩,by simpa [Nat.add_assoc] using b⟩

/-- Simultaneous compression with arbitrary shared exits and initial stocks. -/
theorem compress_all (es : List Nat) (nd : es.Nodup) (ps : List Pile)
    (valid : ∀ p ∈ ps, p.1 ⊆ es ∧ 0 < p.1.length) (bg : Nat → Nat) (q : Nat) :
    Can es bg ps (q + (ps.map credit).sum) ↔ Can es bg (ps.map reducePile) q := by
  induction ps generalizing bg with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨m,n⟩ := p
    obtain ⟨s,h⟩ := valid (m,n) (by simp)
    change m ⊆ es at s
    change 0 < m.length at h
    let k := credit (m,n)
    let r := n - 2*k
    have ck : k = (n+1-m.length)/2 := rfl
    let b := q + (ps.map credit).sum
    have shift (j : Nat) (hj : j ≤ k) (hp : 0 < j → m.length ≤ r+1) :
        Can es bg ((m,r+2*j)::ps) (b+j) ↔ Can es bg ((m,r)::ps) b := by
      induction j with
      | zero => simp
      | succ j prev =>
        rw [show r+2*(j+1) = r+2*j+2 by omega, ← Nat.add_assoc,
          step es m bg ps nd s h _ _ (by have := hp (by omega); omega)]
        exact prev (by omega) (by intro; exact hp (by omega))
    have a := shift k (by omega) (by intro; omega)
    rw [show r+2*k = n by omega] at a
    simp only [List.map_cons,List.sum_cons]
    rw [show q + (credit (m,n) + (ps.map credit).sum) = b+k by unfold b k; omega,a]
    change _ ↔ Can es bg ((m,r)::ps.map reducePile) q
    unfold b
    rw [chooseHead,chooseHead]
    simp only [ih (fun p e => valid p (by simp [e]))]

end Pebbling.Batch

/- A batch can be replaced by a single pooled exit, even after arbitrary
outside arrivals have been included in bg. -/
namespace Pebbling.Batch

theorem output_bound (xs bg : List Nat) :
    2 * output xs bg ≤ xs.sum + bg.sum := by
  induction xs generalizing bg with
  | nil => simp [output]
  | cons x xs ih =>
    specialize ih bg.tail
    cases bg <;> simp [output] at * <;> omega

theorem pool_witness (bg : List Nat) (n : Nat)
    (ne : bg ≠ []) (cap : bg.length ≤ n+1) :
    ∃ xs : List Nat, xs.length = bg.length ∧ xs.sum = n ∧
      output xs bg = (n + bg.sum)/2 := by
  induction bg generalizing n with
  | nil => contradiction
  | cons x bg ih =>
    by_cases h : bg = []
    · subst bg
      exact ⟨[n], by simp, by simp, by simp [output]⟩
    simp only [List.length_cons] at cap
    have pos := List.length_pos_iff.mpr h
    obtain ⟨xs,l,s,v⟩ := ih (n - x%2) h (by omega)
    refine ⟨x%2 :: xs, by simp [l], by simp [s]; omega, ?_⟩
    simp only [output,List.headD_cons,List.tail_cons,List.sum_cons,v]
    omega

theorem pool_iff (bg : List Nat) (n q : Nat)
    (ne : bg ≠ []) (cap : bg.length ≤ n+1) :
    Attains bg.length n q bg ↔ 2*q ≤ n + bg.sum := by
  constructor
  · rintro ⟨xs,_,s,b⟩
    have := output_bound xs bg
    omega
  · intro h
    obtain ⟨xs,l,s,v⟩ := pool_witness bg n ne cap
    exact ⟨xs,l,s,by omega⟩

private theorem ones_bound (xs : List Nat) (d : Nat) :
    output xs (List.replicate d 1) ≤ xs.sum := by
  induction xs generalizing d with
  | nil => simp [output]
  | cons x xs ih =>
    cases d with
    | zero =>
      have := ih 0
      simp [output] at *
      omega
    | succ d =>
      have := ih d
      simp [List.replicate_succ, output] at *
      omega

theorem universal_pool (d n : Nat) (pos : 0 < d) :
    (∀ bg : List Nat, bg.length = d →
      Attains d n ((n + bg.sum)/2) bg) ↔ d ≤ n+1 := by
  constructor
  · intro h
    obtain ⟨xs,_,s,b⟩ := h (List.replicate d 1) (by simp)
    have := ones_bound xs d
    have ones (k : Nat) : (List.replicate k 1).sum = k := by
      induction k <;> simp_all only [List.replicate_zero,List.replicate_succ,
        List.sum_nil,List.sum_cons] <;> omega
    rw [ones] at b
    omega
  · intro cap bg l
    subst d
    exact (pool_iff bg n _ (by intro e; simp [e] at pos) cap).mpr (by omega)

/-- Deliveries already available, and unmatched singles. -/
def basePairs : List Nat → Nat
  | [] => 0
  | b::bs => b/2 + basePairs bs

def singles : List Nat → Nat
  | [] => 0
  | b::bs => b%2 + singles bs

theorem stock_split (bg : List Nat) :
    bg.sum = 2 * basePairs bg + singles bg := by
  induction bg <;> simp only [List.sum_nil, List.sum_cons, basePairs, singles] <;> omega

private theorem marginal_bound (xs bg : List Nat) (l : xs.length = bg.length) :
    output xs bg ≤ basePairs bg + xs.sum := by
  induction xs generalizing bg with
  | nil => simp [output]
  | cons x xs ih =>
    cases bg with
    | nil => simp at l
    | cons b bs =>
      specialize ih bs (by simpa using l)
      simp only [output, List.headD_cons, List.tail_cons, basePairs, List.sum_cons]
      omega

/-- Repair odd stocks while tokens remain. The last exit absorbs any surplus. -/
theorem optimal_split (bg : List Nat) (n : Nat) (ne : bg ≠ []) :
    ∃ xs : List Nat, xs.length = bg.length ∧ xs.sum = n ∧
      output xs bg = min (basePairs bg + n) ((bg.sum + n)/2) := by
  induction bg generalizing n with
  | nil => contradiction
  | cons b bs ih =>
    by_cases e : bs = []
    · subst bs
      exact ⟨[n], rfl, by simp, by simp [output, basePairs]; omega⟩
    let t := min n (b%2)
    obtain ⟨xs,l,s,h⟩ := ih (n-t) e
    have split := stock_split bs
    refine ⟨t::xs, by simp [l], by simp [s]; unfold t; omega, ?_⟩
    simp only [output, List.headD_cons, List.tail_cons, h, List.sum_cons, basePairs]
    unfold t at *
    omega

theorem exact_quota (bg : List Nat) (n q : Nat) (ne : bg ≠ []) :
    Attains bg.length n q bg ↔ q ≤ basePairs bg + n ∧ 2*q ≤ bg.sum + n := by
  constructor
  · rintro ⟨xs,l,s,h⟩
    have := marginal_bound xs bg l
    have := output_bound xs bg
    omega
  · intro h
    obtain ⟨xs,l,s,v⟩ := optimal_split bg n ne
    exact ⟨xs,l,s,by omega⟩

theorem parity_pool_iff (bg : List Nat) (n : Nat) (ne : bg ≠ []) :
    Attains bg.length n ((bg.sum + n)/2) bg ↔ singles bg ≤ n+1 := by
  rw [exact_quota bg n _ ne]
  have := stock_split bg
  omega

/-- Outside arrivals create at most one new odd stock per token. -/
theorem arrival_bound (bg arrivals : List Nat) (l : bg.length = arrivals.length) :
    singles (List.zipWith Nat.add bg arrivals) ≤ singles bg + arrivals.sum := by
  induction bg generalizing arrivals with
  | nil => simp [singles]
  | cons b bs ih =>
    cases arrivals with
    | nil => simp at l
    | cons a rest =>
      specialize ih rest (by simpa using l)
      simp only [List.zipWith, singles, List.sum_cons]
      change (b+a)%2 + _ ≤ _
      omega

theorem pool_after_arrivals (bg arrivals : List Nat) (n : Nat)
    (ne : bg ≠ []) (l : bg.length = arrivals.length)
    (budget : singles bg + arrivals.sum ≤ n+1) :
    let final := List.zipWith Nat.add bg arrivals
    Attains final.length n ((final.sum + n)/2) final := by
  intro final
  have pos : final ≠ [] := by
    apply List.length_pos_iff.mp
    simpa [final, ← l] using List.length_pos_iff.mpr ne
  exact (parity_pool_iff final n pos).mpr (Nat.le_trans (arrival_bound bg arrivals l) budget)

/-- Reserve the initially odd exits and the exit side of a cover. -/
def reserve (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x::xs => (if p 0 then 1 else x%2) + reserve (fun i => p (i+1)) xs

def outside (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x::xs => (if p 0 then 0 else x) + outside (fun i => p (i+1)) xs

theorem reserve_bounds (p : Nat → Bool) (xs : List Nat) :
    singles xs ≤ reserve p xs ∧ outside p xs ≤ xs.sum := by
  induction xs generalizing p with
  | nil => simp [singles, reserve, outside]
  | cons x xs ih =>
    specialize ih (fun i => p (i+1))
    simp only [singles, reserve, outside, List.sum_cons]
    split <;> omega

theorem reserve_step (p : Nat → Bool) (xs a : List Nat)
    (l : xs.length = a.length) :
    reserve p (List.zipWith Nat.add xs a) ≤ reserve p xs + outside p a := by
  induction xs generalizing p a with
  | nil => simp [reserve]
  | cons x xs ih =>
    cases a with
    | nil => simp at l
    | cons y ys =>
      specialize ih (fun i => p (i+1)) ys (by simpa using l)
      simp only [List.zipWith, reserve, outside, Nat.add_eq]
      split <;> omega

/-- Each row records one outside source's arrivals in this block.
Unpaid sources can reach only reserved exits within the block. -/
inductive Covered (p : Nat → Bool) : List Nat → List Nat → Nat → Prop
  | start (bg) : Covered p bg bg 0
  | step {bg xs cost} (prev : Covered p bg xs cost)
      (a : List Nat) (l : xs.length = a.length) (k : Nat)
      (charge : outside p a = 0 ∨ a.sum ≤ k) :
      Covered p bg (List.zipWith Nat.add xs a) (cost+k)

theorem covered_bound {p bg final cost} (h : Covered p bg final cost) :
    final.length = bg.length ∧ reserve p final ≤ reserve p bg + cost := by
  induction h with
  | start => simp
  | step prev a l k charge ih =>
    have := reserve_step p _ a l
    have b := (reserve_bounds p a).2
    constructor
    · simp [← l, ih.1]
    · omega

theorem pool_of_cover {p bg final cost} (h : Covered p bg final cost)
    (n : Nat) (ne : bg ≠ []) (budget : reserve p bg + cost ≤ n+1) :
    Attains final.length n ((final.sum + n)/2) final := by
  obtain ⟨l, b⟩ := covered_bound h
  have pos : final ≠ [] := by
    apply List.length_pos_iff.mp
    rw [l]
    exact List.length_pos_iff.mpr ne
  apply (parity_pool_iff final n pos).mpr
  have := (reserve_bounds p final).1
  omega

end Pebbling.Batch

namespace Pebbling.Batch

/-- Largest admissible parity below a cap, truncated at zero. -/
def parityCap (cap mass : Nat) := cap - ((cap + mass) % 2)

theorem forced_cap {p bg final cost} (h : Covered p bg final cost)
    (k : Nat) (mass : final.sum = bg.sum + k) :
    singles final ≤ parityCap (reserve p bg + cost) (bg.sum + k) := by
  have := (covered_bound h).2
  have := (reserve_bounds p final).1
  have := stock_split final
  unfold parityCap
  omega

theorem singles_length (xs : List Nat) : singles xs ≤ xs.length := by
  induction xs <;> simp only [singles, List.length_nil, List.length_cons] <;> omega

/-- Each component is closed under forced groups. Optional arrivals
are charged either by count or by the remaining room in the component. -/
inductive Components : List Nat → Nat → Prop
  | nil : Components [] 0
  | cons {p bg final cost rest budget} (forced : Covered p bg final cost)
      (k : Nat) (mass : final.sum = bg.sum + k)
      (a : List Nat) (len : final.length = a.length)
      (charge : Nat)
      (paid : a.sum ≤ charge ∨ final.length ≤
        parityCap (reserve p bg + cost) (bg.sum + k) + charge)
      (tail : Components rest budget) :
      Components (List.zipWith Nat.add final a ++ rest)
        (parityCap (reserve p bg + cost) (bg.sum + k) + charge + budget)

theorem singles_append (xs ys : List Nat) :
    singles (xs ++ ys) = singles xs + singles ys := by
  induction xs <;> simp [singles, *, Nat.add_assoc]

theorem Components.bound {xs b} (h : Components xs b) : singles xs ≤ b := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons forced k mass a len charge paid tail ih =>
    rw [singles_append]
    apply Nat.add_le_add _ ih
    rcases paid with small | full
    · exact Nat.le_trans (arrival_bound _ a len)
        (Nat.add_le_add (forced_cap forced k mass) small)
    · apply Nat.le_trans (singles_length _)
      simpa [← len] using full

theorem pool_of_components {xs b} (h : Components xs b)
    (n : Nat) (ne : xs ≠ []) (budget : b ≤ n+1) :
    Attains xs.length n ((xs.sum + n)/2) xs :=
  (parity_pool_iff xs n ne).mpr (Nat.le_trans h.bound budget)

end Pebbling.Batch

namespace Pebbling.Batch

/-- Join disjoint blocks before routing a group that touches both.
The group may also be internal to a previously joined block. -/
def mergeCap (width bound tokens mass : Nat) :=
  parityCap (min width (bound + tokens)) (mass + tokens)

theorem routed_sum (xs a : List Nat) (l : xs.length = a.length) : (List.zipWith Nat.add xs a).sum = xs.sum + a.sum := by
    induction xs generalizing a with
    | nil => cases a <;> simp_all
    | cons x xs ih =>
      cases a with
      | nil => simp at l
      | cons y ys =>
        specialize ih ys (by simpa using l)
        simp only [List.zipWith, List.sum_cons, ih, Nat.add_eq]
        omega

theorem merge_bound (xs a : List Nat) (b : Nat) (h : singles xs ≤ b)
    (l : xs.length = a.length) :
    singles (List.zipWith Nat.add xs a) ≤ mergeCap xs.length b a.sum xs.sum := by
  have total := routed_sum xs a l
  have width := singles_length (List.zipWith Nat.add xs a)
  simp only [List.length_zipWith, ← l, Nat.min_self] at width
  have := stock_split (List.zipWith Nat.add xs a)
  have := arrival_bound xs a l
  unfold mergeCap parityCap
  omega

/-- A routing certificate in merge order. Each arrival vector is local
to its current block. Joining blocks itself spends no tokens. -/
inductive Hierarchy : List Nat → Nat → Prop
  | start (xs) : Hierarchy xs (singles xs)
  | join {xs ys b c} (left : Hierarchy xs b) (right : Hierarchy ys c) :
      Hierarchy (xs ++ ys) (b+c)
  | route {xs b} (prev : Hierarchy xs b) (a : List Nat)
      (l : xs.length = a.length) :
      Hierarchy (List.zipWith Nat.add xs a) (mergeCap xs.length b a.sum xs.sum)

theorem Hierarchy.bound {xs b} (h : Hierarchy xs b) : singles xs ≤ b := by
  induction h with
  | start => exact Nat.le_refl _
  | join _ _ ih jh => rw [singles_append]; exact Nat.add_le_add ih jh
  | route _ a l ih => exact merge_bound _ a _ ih l

/-- Take both certificates on the same stocks before charging optional
arrivals. A charge can pay for the tokens or saturate the block. -/
theorem hierarchical_charge {xs b c} (tree : Hierarchy xs b)
    (other : singles xs ≤ c) (a : List Nat) (l : xs.length = a.length)
    (charge : Nat) (paid : a.sum ≤ charge ∨ xs.length ≤ min b c + charge) :
    singles (List.zipWith Nat.add xs a) ≤ min b c + charge := by
  rcases paid with small | full
  · exact Nat.le_trans (arrival_bound xs a l)
      (Nat.add_le_add (Nat.le_min.mpr ⟨tree.bound, other⟩) small)
  · apply Nat.le_trans (singles_length _)
    simpa [← l] using full

end Pebbling.Batch

namespace Pebbling.Batch

/-- Assemble independently certified blocks, including mixed choices
of cover and hierarchy bounds, into one pooling decision. -/
theorem pool_of_blocks (blocks : List (List Nat × Nat))
    (valid : ∀ p ∈ blocks, singles p.1 ≤ p.2)
    (n : Nat) (ne : (blocks.map Prod.fst).flatten ≠ [])
    (budget : (blocks.map Prod.snd).sum ≤ n+1) :
    let xs := (blocks.map Prod.fst).flatten
    Attains xs.length n ((xs.sum + n)/2) xs := by
  apply (parity_pool_iff _ n ne).mpr
  apply Nat.le_trans _ budget
  clear ne budget
  induction blocks with
  | nil => simp [singles]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, singles_append, List.sum_cons]
    exact Nat.add_le_add (valid p (by simp)) (ih (fun q h => valid q (by simp [h])))

/-- Realize the cap by filling even entries first, leaving any surplus
at the last entry. No search over weak compositions is needed. -/
theorem fill_even (xs : List Nat) (k : Nat) (ok : xs = [] → k = 0) :
    ∃ a : List Nat, xs.length = a.length ∧ a.sum = k ∧
      (List.zipWith Nat.add xs a).sum = xs.sum + k ∧
      singles (List.zipWith Nat.add xs a) = mergeCap xs.length (singles xs) k xs.sum := by
  induction xs generalizing k with
  | nil =>
    specialize ok rfl
    subst k
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      refine ⟨[k], rfl, ?_⟩
      simp only [List.sum_cons, List.sum_nil, List.zipWith, Nat.add_eq, singles,
        List.length_cons, List.length_nil, mergeCap, parityCap]
      omega
    let d := min k (1 - x%2)
    obtain ⟨a,l,t,m,b⟩ := ih (k-d) (fun e => (h e).elim)
    rw [l] at b
    refine ⟨d::a, ?_⟩
    simp only [List.length_cons, List.sum_cons, List.zipWith, Nat.add_eq, singles, t, m, b, l]
    have w := singles_length xs
    rw [l] at w
    have p := stock_split xs
    unfold mergeCap parityCap
    dsimp [d]
    have pos : 0 < a.length := l ▸ List.length_pos_iff.mpr h
    refine ⟨trivial, ?_⟩
    simp only [Nat.min_def]
    repeat' split <;> try omega

/-- A laminar routing plan. Each internal batch can use its entire subtree. -/
inductive Plan where
  | stock (xs : List Nat)
  | join (left right : Plan)
  | batch (child : Plan) (k : Nat)

inductive Runs : Plan → List Nat → Prop
  | stock (xs) : Runs (.stock xs) xs
  | join {p q xs ys} : Runs p xs → Runs q ys → Runs (.join p q) (xs ++ ys)
  | batch {p xs k} (prev : Runs p xs) (a : List Nat) (l : xs.length = a.length)
      (spent : a.sum = k) :
      Runs (.batch p k) (List.zipWith Nat.add xs a)

/-- One outcome simultaneously witnesses the common width, mass and
sharp hierarchy bound for every routing of this plan. -/
theorem Runs.sharp {p xs} (run : Runs p xs) :
    ∃ ys, Runs p ys ∧ ∀ zs, Runs p zs →
      zs.length = ys.length ∧ zs.sum = ys.sum ∧ Hierarchy zs (singles ys) := by
  induction run with
  | stock xs =>
    refine ⟨xs, .stock _, ?_⟩
    intro zs hz
    cases hz
    exact ⟨rfl, rfl, .start _⟩
  | join _ _ ih jh =>
    obtain ⟨x,hx,u⟩ := ih
    obtain ⟨y,hy,v⟩ := jh
    refine ⟨_, .join hx hy, ?_⟩
    intro zs hz
    cases hz with
    | join left right =>
      obtain ⟨l,m,b⟩ := u _ left
      obtain ⟨r,n,c⟩ := v _ right
      simp only [List.length_append, List.sum_append, singles_append, l, r, m, n]
      exact ⟨trivial, trivial, .join b c⟩
  | batch prev a l spent ih =>
    subst_vars
    obtain ⟨y,hy,u⟩ := ih
    have len := (u _ prev).1
    obtain ⟨d,w,t,m,b⟩ := fill_even y a.sum (by
      intro e
      have : a.length = 0 := by rw [← l, len, e]; rfl
      rw [List.length_eq_zero_iff.mp this]; rfl)
    refine ⟨List.zipWith Nat.add y d, Runs.batch hy d w t, ?_⟩
    intro zs hz
    cases hz with
    | batch prior arr size cost =>
      obtain ⟨r,n,c⟩ := u _ prior
      have cert := Hierarchy.route c arr size
      rw [r,n,cost] at cert
      rw [b, m, routed_sum _ _ size]
      simp only [List.length_zipWith, ← size, ← w, r, n, cost, Nat.min_self]
      exact ⟨trivial, trivial, cert⟩

theorem Runs.maximum {p xs} (run : Runs p xs) :
    ∃ ys, Runs p ys ∧ ∀ zs, Runs p zs → singles zs ≤ singles ys := by
  obtain ⟨ys, hy, sharp⟩ := run.sharp
  exact ⟨ys, hy, fun zs hz => (sharp zs hz).2.2.bound⟩

/-! Two independent local routings share one escape exit. Each real
exit gets one extra pebble, so pairs reward odd original totals. -/
def mirrored (x y : List Nat) (a b : Nat) :=
  x.map Nat.succ ++ y.map Nat.succ ++ [a+b]

private theorem complement (x : List Nat) :
    2 * basePairs (x.map Nat.succ) = x.sum + singles x := by
  induction x <;> simp only [List.map_nil, List.map_cons, basePairs,
    List.sum_nil, List.sum_cons, singles] <;> omega

private theorem pairs_append (x y : List Nat) :
    basePairs (x ++ y) = basePairs x + basePairs y := by
  induction x with
  | nil => simp [basePairs]
  | cons a x ih => simp [basePairs, ih, Nat.add_assoc]

theorem mirrored_identity {x y : List Nat} {a b mass : Nat}
    (hx : x.sum + a = mass) (hy : y.sum + b = mass) :
    2 * basePairs (mirrored x y a b) + (a+b)%2 =
      2 * mass + singles x + singles y := by
  simp only [mirrored, pairs_append, basePairs]
  have := complement x
  have := complement y
  omega

/-- R records final local piles and escaped token count. The equivalence
also holds for empty feasible sets and arbitrary crossing masks. -/
theorem mirrored_threshold (R : List Nat → Nat → Prop) (mass q : Nat)
    (fixed : ∀ x a, R x a → x.sum + a = mass) :
    (∃ x a, R x a ∧ q ≤ singles x) ↔
    ∃ x y a b, R x a ∧ R y b ∧ mass + q ≤ basePairs (mirrored x y a b) := by
  constructor
  · rintro ⟨x,a,h,t⟩
    refine ⟨x,x,a,a,h,h,?_⟩
    have := mirrored_identity (fixed x a h) (fixed x a h)
    omega
  · rintro ⟨x,y,a,b,h,g,t⟩
    have := mirrored_identity (fixed x a h) (fixed y b g)
    by_cases e : q ≤ singles x
    · exact ⟨x,a,h,e⟩
    exact ⟨y,b,g,by omega⟩

/-- Every optimal doubled certificate gives two optimal projections. -/
theorem mirrored_project (R : List Nat → Nat → Prop) (mass : Nat)
    (fixed : ∀ x a, R x a → x.sum + a = mass)
    {x y a b} (h : R x a) (g : R y b)
    (best : ∀ z c, R z c →
      basePairs (mirrored z z c c) ≤ basePairs (mirrored x y a b)) :
    singles x = singles y ∧ (a+b)%2 = 0 ∧
    ∀ z c, R z c → singles z ≤ singles x := by
  have t := mirrored_identity (fixed x a h) (fixed y b g)
  have bound : ∀ z c, R z c → 2 * singles z + (a+b)%2 ≤ singles x + singles y := by
    intro z c r
    have := mirrored_identity (fixed z c r) (fixed z c r)
    have := best z c r
    omega
  have := bound x a h
  have := bound y b g
  refine ⟨by omega, by omega, ?_⟩
  intro z c r
  have := bound z c r
  omega

/-- One seed selects the parity at which the pair score rounds down. -/
def seeded (x : List Nat) (a seed : Nat) :=
  x.map Nat.succ ++ [a + seed]

theorem seeded_identity {x : List Nat} {a mass : Nat} (seed : Nat)
    (h : x.sum + a = mass) :
    2 * basePairs (seeded x a seed) + (a + seed) % 2 =
      mass + singles x + seed := by
  simp only [seeded, pairs_append, basePairs]
  have := complement x
  omega

/-- Make the target even. Every witness projects directly. -/
theorem seeded_threshold {x : List Nat} {a mass : Nat} (q : Nat)
    (h : x.sum + a = mass) :
    let seed := (mass + q) % 2
    q ≤ singles x ↔ mass + q + seed ≤ 2 * basePairs (seeded x a seed) := by
  dsimp only
  have := seeded_identity ((mass + q) % 2) h
  omega

/-- Two single-copy optimal scores recover the maximum odd count
even when their optimizers use different routes. -/
theorem seeded_maximum (R : List Nat → Nat → Prop) (mass : Nat)
    (fixed : ∀ x a, R x a → x.sum + a = mass)
    (score : Nat → Nat)
    (attain : ∀ s, s ≤ 1 → ∃ x a, R x a ∧ basePairs (seeded x a s) = score s)
    (upper : ∀ s, s ≤ 1 → ∀ x a, R x a → basePairs (seeded x a s) ≤ score s) :
    let best := min (2 * score 0 + 1) (2 * score 1) - mass
    (∀ x a, R x a → singles x ≤ best) ∧ ∃ x a, R x a ∧ singles x = best := by
  intro best
  have cap : ∀ x a, R x a → singles x ≤ best := by
    intro x a h
    have := seeded_identity 0 (fixed x a h)
    have := seeded_identity 1 (fixed x a h)
    have := upper 0 (by decide) x a h
    have := upper 1 (by decide) x a h
    unfold best
    omega
  refine ⟨cap, ?_⟩
  obtain ⟨x,a,h,e⟩ := attain 0 (by decide)
  obtain ⟨y,b,g,f⟩ := attain 1 (by decide)
  have := seeded_identity 0 (fixed x a h)
  have := seeded_identity 1 (fixed y b g)
  have := cap x a h
  have := cap y b g
  by_cases t : singles x = best
  · exact ⟨x,a,h,t⟩
  exact ⟨y,b,g,by unfold best at *; omega⟩

end Pebbling.Batch
