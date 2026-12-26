import Init

namespace Pebbling.Layer.Stable

abbrev Point := Int × Int

/-- Capacities after subtracting base demands and adding the common shift. -/
def Covers (e t : Int) (xs : List Point) : Prop :=
  ∀ i : Int, 0 ≤ i → i ≤ e+t → ∃ a ∈ xs, i ≤ a.1+t ∧ e ≤ a.2+i

/-- Incoming split s. The recursive call starts just past the selected point. -/
def Path (ps : List Point) (e t : Int) : Nat → Int → Prop
  | 0, _ => False
  | h+1, s => ∃ a ∈ ps, s ≤ a.1+t ∧ e ≤ a.2+s ∧
      (e ≤ a.1 ∨ Path ps e t h (a.1+t+1))

theorem path_spec (ps : List Point) (e t : Int) (h : Nat) (s : Int)
    (hs : s ≤ e+t) :
    Path ps e t h s ↔ ∃ xs ⊆ ps, xs.length ≤ h ∧
      ∀ i : Int, s ≤ i → i ≤ e+t → ∃ a ∈ xs, i ≤ a.1+t ∧ e ≤ a.2+i := by
  induction h generalizing s with
  | zero =>
    rw [Path]
    constructor
    · exact False.elim
    · rintro ⟨xs,_,len,cov⟩
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      simpa using cov s (by omega) hs
  | succ h ih =>
    rw [Path]
    constructor
    · rintro ⟨a,ha,x,y,tail⟩
      by_cases done : e ≤ a.1
      · refine ⟨[a],by simpa,by simp,?_⟩
        intro i lo hi
        exact ⟨a,by simp,by omega,by omega⟩
      obtain ⟨xs,sub,len,cov⟩ := (ih (a.1+t+1) (by omega)).mp (tail.resolve_left done)
      refine ⟨a::xs,List.cons_subset.mpr ⟨ha,sub⟩,by simpa,?_⟩
      intro i lo hi
      by_cases r : i ≤ a.1+t
      · exact ⟨a,by simp,r,by omega⟩
      obtain ⟨b,hb,v,w⟩ := cov i (by omega) hi
      exact ⟨b,List.mem_cons_of_mem _ hb,v,w⟩
    · rintro ⟨xs,sub,len,cov⟩
      obtain ⟨a,ha,x,y⟩ := cov s (by omega) hs
      refine ⟨a,sub ha,x,y,?_⟩
      by_cases done : e ≤ a.1
      · exact Or.inl done
      obtain ⟨us,vs,rfl⟩ := List.append_of_mem ha
      apply Or.inr
      apply (ih _ (by omega)).mpr
      refine ⟨us ++ vs,?_,?_,?_⟩
      · intro b hb
        apply sub
        simp at hb ⊢
        exact hb.imp_right Or.inr
      · simp only [List.length_append,List.length_cons] at len ⊢
        omega
      · intro i lo hi
        obtain ⟨b,hb,v,w⟩ := cov i (by omega) hi
        have ne : b ≠ a := by intro eq; subst b; omega
        exact ⟨b,by simpa [ne] using hb,v,w⟩

/-- Bottleneck cost of extending a chain after reaching intercept x. -/
def Cost (ps : List Point) (e : Int) : Nat → Int → Int → Prop
  | 0, _, _ => False
  | h+1, x, c => ∃ a ∈ ps, x < a.1 ∧
      ((e ≤ a.1 ∧ c = e-x-a.2-1) ∨
       ∃ b, Cost ps e h a.1 b ∧ c = max (e-x-a.2-1) b)

theorem cost_spec (ps : List Point) (e t : Int) (h : Nat) (x : Int) :
    Path ps e t h (x+t+1) ↔ ∃ c, Cost ps e h x c ∧ c ≤ t := by
  induction h generalizing x with
  | zero => simp [Path,Cost]
  | succ h ih =>
    rw [Path]
    constructor
    · rintro ⟨a,ha,u,v,done|tail⟩
      · exact ⟨_,by rw [Cost]; exact ⟨a,ha,by omega,Or.inl ⟨done,rfl⟩⟩,by omega⟩
      obtain ⟨b,hb,le⟩ := (ih a.1).mp tail
      refine ⟨max (e-x-a.2-1) b,?_,by omega⟩
      rw [Cost]
      exact ⟨a,ha,by omega,Or.inr ⟨b,hb,rfl⟩⟩
    · rintro ⟨c,hc,le⟩
      rw [Cost] at hc
      obtain ⟨a,ha,u,v⟩ := hc
      rcases v with ⟨done,rfl⟩ | ⟨b,hb,rfl⟩
      · exact ⟨a,ha,by omega,by omega,Or.inl done⟩
      exact ⟨a,ha,by omega,by omega,Or.inr ((ih a.1).mpr ⟨b,hb,by omega⟩)⟩

theorem onset_iff (ps : List Point) (e t : Int) (h : Nat) (hn : 0 ≤ e+t) :
    (∃ xs ⊆ ps, xs.length ≤ h+1 ∧ Covers e t xs) ↔
    ∃ a ∈ ps, e ≤ a.2 ∧ -a.1 ≤ t ∧
      (e ≤ a.1 ∨ ∃ c, Cost ps e h a.1 c ∧ c ≤ t) := by
  unfold Covers
  rw [← path_spec ps e t (h+1) 0 hn, Path]
  simp only [cost_spec, Int.add_zero]
  constructor
  · rintro ⟨a,ha,x,y,z⟩
    exact ⟨a,ha,y,by omega,z⟩
  · rintro ⟨a,ha,y,x,z⟩
    exact ⟨a,ha,by omega,y,z⟩


/-- Forward chains with a fixed start, at most h edges and shift bound t.
Membership of the endpoints is supplied by the caller. -/
inductive Reach (ps : List Point) (e t : Int) (s : Point) : Nat → Point → Prop
  | start : Reach ps e t s 0 s
  | keep {h a} : Reach ps e t s h a → Reach ps e t s (h+1) a
  | step {h a b} : Reach ps e t s h a → a ∈ ps → a.1 < b.1 →
      e - a.1 - b.2 - 1 ≤ t → Reach ps e t s (h+1) b

theorem waitAt (ps : List Point) (e t : Int) (u : Point) (h : Nat) :
    Reach ps e t u h u := by
  induction h with
  | zero => exact .start
  | succ _ ih => exact .keep ih

/-- Replace the initial segment by a later start u, and stop
at v instead of overshooting it. This includes the case u = v. -/
theorem clip {ps : List Point} {e t : Int} {s a : Point} {h : Nat}
    (order : ∀ x ∈ ps, ∀ y ∈ ps, x.1 ≤ y.1 → y.2 ≤ x.2)
    (chain : Reach ps e t s h a) (ha : a ∈ ps)
    {u v : Point} (hu : u ∈ ps) (hv : v ∈ ps)
    (lo : s.1 ≤ u.1) (mid : u.1 ≤ v.1) (hi : v.1 ≤ a.1)
    (unique : ∀ x ∈ ps, ∀ y ∈ ps, x.1 = y.1 → x = y) :
    Reach ps e t u h v := by
  induction chain generalizing v with
  | start =>
    rw [unique v hv u hu (by omega)]
    exact .start
  | keep _ ih => exact .keep (ih ha hv mid hi)
  | @step h x y prev hx inc paid ih =>
    by_cases before : v.1 ≤ x.1
    · exact .keep (ih hx hv mid before)
    have better := order v hv y ha hi
    by_cases early : x.1 ≤ u.1
    · have idle : Reach ps e t u h u := by
        exact waitAt ps e t u h
      by_cases eq : u.1 = v.1
      · rw [unique v hv u hu eq.symm]
        exact .keep idle
      exact .step idle hu (by omega) (by omega)
    exact .step (ih hx hx (by omega) (by omega)) hx (by omega) (by omega)

/-- A candidate stores (sent intercept, previous row cost). -/
def extendCost (q : Int) (a : Point) := max a.2 (q-a.1)

/-- The two neighbors of the crossing suffice. The disjunction for each
competitor also permits a one-sided crossing at either boundary. -/
theorem crossing_min (q : Int) (candidates neighbors : List Point)
    (sub : neighbors ⊆ candidates)
    (bracket : ∀ a ∈ candidates, ∃ b ∈ neighbors,
      (a.1 ≤ b.1 ∧ b.1+b.2 < q) ∨ (b.2 ≤ a.2 ∧ q ≤ b.1+b.2))
    (t : Int) :
    (∃ a ∈ candidates, extendCost q a ≤ t) ↔
    (∃ b ∈ neighbors, extendCost q b ≤ t) := by
  constructor
  · rintro ⟨a,ha,le⟩
    obtain ⟨b,hb,h⟩ := bracket a ha
    refine ⟨b,hb,?_⟩
    unfold extendCost at *
    omega
  · rintro ⟨b,hb,le⟩
    exact ⟨b,sub hb,le⟩

end Pebbling.Layer.Stable

namespace Pebbling.Layer.Stable

/-- A bottleneck is attained on an actual forward edge. -/
theorem cost_edge {ps : List Point} {e c : Int} {h : Nat} {a : Point}
    (ha : a ∈ ps) (hc : Cost ps e h a.1 c) :
    ∃ u ∈ ps, ∃ v ∈ ps, u.1 < v.1 ∧ c = e-u.1-v.2-1 := by
  induction h generalizing a c with
  | zero => simp [Cost] at hc
  | succ h ih =>
    rw [Cost] at hc
    obtain ⟨v,hv,lt,tail⟩ := hc
    rcases tail with ⟨_,rfl⟩ | ⟨b,hb,rfl⟩
    · exact ⟨a,ha,v,hv,lt,rfl⟩
    by_cases le : b ≤ e-a.1-v.2-1
    · exact ⟨a,ha,v,hv,lt,by omega⟩
    rw [show max (e-a.1-v.2-1) b = b by omega]
    exact ih hv hb

def Feasible (ps : List Point) (e : Int) (n : Nat) (t : Int) : Prop :=
  0 ≤ t ∧ 0 ≤ e+t ∧ ∃ xs ⊆ ps, xs.length ≤ n ∧ Covers e t xs

theorem feasible_mono {ps e h t w} (ok : Feasible ps e (h+1) t) (le : t ≤ w) :
    Feasible ps e (h+1) w := by
  obtain ⟨ht,hn,menu⟩ := ok
  obtain ⟨a,ha,y,x,tail⟩ := (onset_iff ps e t h hn).mp menu
  refine ⟨by omega,by omega,(onset_iff ps e w h (by omega)).mpr
    ⟨a,ha,y,by omega,?_⟩⟩
  rcases tail with done | ⟨c,hc,b⟩
  · exact Or.inl done
  exact Or.inr ⟨c,hc,by omega⟩

theorem first_event {ps e h t} (ok : Feasible ps e (h+1) t)
    (prev : ¬ Feasible ps e (h+1) (t-1)) :
    t = max 0 (-e) ∨ (∃ a ∈ ps, e ≤ a.2 ∧ t = -a.1) ∨
    ∃ u ∈ ps, ∃ v ∈ ps, u.1 < v.1 ∧ t = e-u.1-v.2-1 := by
  obtain ⟨ht,hn,menu⟩ := ok
  obtain ⟨a,ha,y,x,tail⟩ := (onset_iff ps e t h hn).mp menu
  by_cases base : t = max 0 (-e)
  · exact Or.inl base
  by_cases start : t = -a.1
  · exact Or.inr (Or.inl ⟨a,ha,y,start⟩)
  have lower : 0 ≤ e+(t-1) := by omega
  have fail : ¬ (e ≤ a.1 ∨ ∃ c, Cost ps e h a.1 c ∧ c ≤ t-1) :=
    fun w => prev ⟨by omega,lower,(onset_iff ps e _ h lower).mpr
      ⟨a,ha,y,by omega,w⟩⟩
  rcases tail with done | ⟨c,hc,b⟩
  · exact False.elim (fail (Or.inl done))
  have : ¬ c ≤ t-1 := fun l => fail (Or.inr ⟨c,hc,l⟩)
  have eq : t = c := by omega
  exact Or.inr (Or.inr (eq.symm ▸ cost_edge ha hc))

/-- Replacing the first choice by a farthest covering point preserves
the size cap, since the remaining suffix can only shrink. -/
theorem greedy_step {ps : List Point} {e t s : Int} {h : Nat} {a : Point}
    (ha : a ∈ ps) (x : s ≤ a.1+t) (y : e ≤ a.2+s)
    (furthest : ∀ b ∈ ps, e ≤ b.2+s → b.1 ≤ a.1) :
    Path ps e t (h+1) s ↔ e ≤ a.1 ∨ Path ps e t h (a.1+t+1) := by
  rw [Path]
  constructor
  · rintro ⟨b,hb,_,start,tail⟩
    have le := furthest b hb start
    by_cases done : e ≤ a.1
    · exact Or.inl done
    have rest := tail.resolve_left (by omega)
    obtain ⟨xs,sub,len,cov⟩ :=
      (path_spec ps e t h (b.1+t+1) (by omega)).mp rest
    exact Or.inr ((path_spec ps e t h _ (by omega : a.1+t+1 ≤ e+t)).mpr
      ⟨xs,sub,len,fun i lo hi => cov i (by omega) hi⟩)
  · exact fun tail => ⟨a,ha,x,y,tail⟩

end Pebbling.Layer.Stable

namespace Pebbling.Layer.Stable

/-- A gap, or h+1 ordered splits with no point spanning consecutive splits.
The first split can be anywhere in the remaining suffix. -/
def Blocked (ps : List Point) (e t : Int) : Nat → Int → Prop
  | 0, s => s ≤ e+t
  | h+1, s => ∃ i : Int, s ≤ i ∧ i ≤ e+t ∧
      ((∀ a ∈ ps, e ≤ a.2+i → a.1+t < i) ∨
       ∃ j : Int, i < j ∧ (∀ a ∈ ps, e ≤ a.2+i → a.1+t < j) ∧
         Blocked ps e t h j)

private theorem rightmost (ps : List Point) (z : Int) :
    (∀ a ∈ ps, a.2 < z) ∨
    ∃ a ∈ ps, z ≤ a.2 ∧ ∀ b ∈ ps, z ≤ b.2 → b.1 ≤ a.1 := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    simp only [List.forall_mem_cons]
    rcases ih with none | ⟨b,hb,y,far⟩
    · by_cases ok : z ≤ a.2
      · exact Or.inr ⟨a,by simp,ok,by simp,fun c hc h => by
          have := none c hc
          omega⟩
      exact Or.inl ⟨by omega,none⟩
    by_cases win : z ≤ a.2 ∧ b.1 ≤ a.1
    · exact Or.inr ⟨a,by simp,win.1,by simp,fun c hc h =>
        Int.le_trans (far c hc h) win.2⟩
    exact Or.inr ⟨b,by simp [hb],y,by omega,far⟩

theorem blocked_iff (ps : List Point) (e t : Int) (h : Nat) (s : Int)
    (hs : s ≤ e+t) : Blocked ps e t h s ↔ ¬ Path ps e t h s := by
  induction h generalizing s with
  | zero => simp [Blocked,Path,hs]
  | succ h ih =>
    rw [Blocked]
    constructor
    · rintro ⟨i,lo,hi,cert⟩ path
      obtain ⟨xs,sub,len,cov⟩ := (path_spec ps e t _ _ hs).mp path
      have suffix := (path_spec ps e t (h+1) i hi).mpr
        ⟨xs,sub,len,fun k l => cov k (by omega)⟩
      rw [Path] at suffix
      obtain ⟨a,ha,x,y,tail⟩ := suffix
      rcases cert with gap | ⟨j,_,sep,rest⟩
      · have := gap a ha y
        omega
      have lt := sep a ha y
      have hj : j ≤ e+t := by
        cases h <;> simp only [Blocked] at rest
        · exact rest
        obtain ⟨_,_,_,_⟩ := rest
        omega
      obtain ⟨zs,zsub,zlen,zcov⟩ :=
        (path_spec ps e t h (a.1+t+1) (by omega)).mp (tail.resolve_left (by omega))
      exact (ih j hj).mp rest ((path_spec ps e t h j hj).mpr
        ⟨zs,zsub,zlen,fun k l => zcov k (by omega)⟩)
    intro fail
    refine ⟨s,by omega,hs,?_⟩
    rcases rightmost ps (e-s) with none | ⟨a,ha,y,far⟩
    · exact Or.inl (fun b hb _ => by have := none b hb; omega)
    have f : ∀ b ∈ ps, e ≤ b.2+s → b.1 ≤ a.1 :=
      fun b hb _ => far b hb (by omega)
    by_cases x : s ≤ a.1+t
    · rw [greedy_step ha x (by omega) f] at fail
      have short : a.1 < e := by
        apply Int.lt_of_not_ge; intro le
        exact fail (Or.inl le)
      exact Or.inr ⟨a.1+t+1,by omega,fun b hb h => by
        have := f b hb h
        omega, (ih _ (by omega)).mpr (fun p => fail (Or.inr p))⟩
    exact Or.inl (fun b hb h => by have := f b hb h; omega)

end Pebbling.Layer.Stable

namespace Pebbling.Layer.Stable

def price (w : Point → Nat) (xs : List Point) := (xs.map w).sum

def Suffix (e t s : Int) (xs : List Point) : Prop :=
  ∀ i : Int, s ≤ i → i ≤ e+t → ∃ a ∈ xs, i ≤ a.1+t ∧ e ≤ a.2+i

/-- Remaining value decreases by at most the price of any usable point. -/
def Potential (ps : List Point) (w : Point → Nat) (e t : Int) (v : Int → Nat) :=
  (∀ s, e+t < s → v s = 0) ∧
  ∀ s, s ≤ e+t → ∀ a ∈ ps, s ≤ a.1+t → e ≤ a.2+s →
    v s ≤ w a + v (a.1+t+1)

theorem Potential.bound {ps w e t v} (hv : Potential ps w e t v)
    {xs : List Point} (sub : xs ⊆ ps) {s} (cov : Suffix e t s xs) :
    v s ≤ price w xs := by
  by_cases done : e+t < s
  · rw [hv.1 s done]; exact Nat.zero_le _
  obtain ⟨a,ha,x,y⟩ := cov s (by omega) (by omega)
  have step := hv.2 s (by omega) a (sub ha) x y
  obtain ⟨us,vs,rfl⟩ := List.append_of_mem ha
  have smaller : us ++ vs ⊆ ps := by
    intro b hb
    apply sub
    simp at hb ⊢
    exact hb.imp_right Or.inr
  have tail : Suffix e t (a.1+t+1) (us ++ vs) := by
    intro i lo hi
    obtain ⟨b,hb,u,z⟩ := cov i (by omega) hi
    have ne : b ≠ a := by intro eq; subst b; omega
    exact ⟨b,by simpa [ne] using hb,u,z⟩
  have h := Potential.bound hv smaller tail
  simp only [price,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at h ⊢
  omega
termination_by xs.length
decreasing_by simp_all only [List.length_append, List.length_cons] <;> omega

private theorem cappedMin (P : Nat → Prop) (k : Nat) :
    ∃ n, n ≤ k ∧ (n = k ∨ P n) ∧ ∀ m, P m → n ≤ m := by
  induction k with
  | zero => exact ⟨0,by omega,Or.inl rfl,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,le,h,low⟩ := ih
    by_cases ok : P n
    · exact ⟨n,by omega,Or.inr ok,low⟩
    have := h.resolve_right ok
    refine ⟨k+1,by omega,Or.inl rfl,?_⟩
    intro m hm
    have := low m hm
    have ne : n ≠ m := by intro eq; subst m; contradiction
    omega

/-- Exact duality even for an uncovered split, by capping values at k. -/
theorem monotone_price_duality (ps : List Point) (w : Point → Nat) (e t : Int) (k : Nat) :
    (∀ xs ⊆ ps, Covers e t xs → k ≤ price w xs) ↔
    ∃ v, Potential ps w e t v ∧ v 0 = k ∧ ∀ i j, i ≤ j → v j ≤ v i := by
  constructor
  · intro lower
    let P := fun s n => ∃ xs ⊆ ps, Suffix e t s xs ∧ price w xs = n
    have ex := fun s => cappedMin (P s) k
    let v := fun s => Classical.choose (ex s)
    have spec (s) : v s ≤ k ∧ (v s = k ∨ P s (v s)) ∧ ∀ m, P s m → v s ≤ m :=
      Classical.choose_spec (ex s)
    refine ⟨v,⟨?_,?_⟩,?_,?_⟩
    · intro s done
      exact Nat.eq_zero_of_le_zero ((spec s).2.2 0
        ⟨[],by simp,fun i lo hi => by omega,rfl⟩)
    · intro s _ a ha x y
      rcases (spec (a.1+t+1)).2.1 with eq | ⟨xs,sub,cov,cost⟩
      · have := (spec s).1
        omega
      apply (spec s).2.2
      refine ⟨a::xs,List.cons_subset.mpr ⟨ha,sub⟩,?_,by simp [price] at cost ⊢; omega⟩
      intro i lo hi
      by_cases r : i ≤ a.1+t
      · exact ⟨a,by simp,r,by omega⟩
      obtain ⟨b,hb,u,z⟩ := cov i (by omega) hi
      exact ⟨b,List.mem_cons_of_mem _ hb,u,z⟩
    · rcases (spec 0).2.1 with eq | ⟨xs,sub,cov,cost⟩
      · exact eq
      exact Nat.le_antisymm (spec 0).1 (cost ▸ lower xs sub cov)
    · intro i j hij
      rcases (spec i).2.1 with eq | ⟨xs,sub,cov,cost⟩
      · rw [eq]; exact (spec j).1
      exact (spec j).2.2 _ ⟨xs,sub,fun z lo hi => cov z (by omega) hi,cost⟩
  · rintro ⟨v,hv,rfl,_⟩ xs sub cov
    exact hv.bound sub (s := 0) cov

theorem price_duality (ps : List Point) (w : Point → Nat) (e t : Int) (k : Nat) :
    (∀ xs ⊆ ps, Covers e t xs → k ≤ price w xs) ↔
    ∃ v, Potential ps w e t v ∧ v 0 = k := by
  constructor
  · intro h
    obtain ⟨v,hv,eq,_⟩ := (monotone_price_duality ps w e t k).mp h
    exact ⟨v,hv,eq⟩
  · rintro ⟨v,hv,rfl⟩ xs sub cov
    exact hv.bound sub (s := 0) cov

end Pebbling.Layer.Stable

namespace Pebbling.Layer.Stable

def depth (e t s : Int) (xs : List Point) : Nat :=
  price (fun a => if s ≤ a.1+t ∧ e ≤ a.2+s then 1 else 0) xs

/-- Unspent price after charging the drops before s. -/
def residual (w : Point → Nat) (v : Int → Nat) (t s : Int) (a : Point) :=
  min (w a) (v s - v (a.1+t+1))

theorem charge_step {ps w e t v} (hv : Potential ps w e t v)
    (mono : ∀ i j, i ≤ j → v j ≤ v i) {s} (hs : s ≤ e+t)
    {xs : List Point} (sub : xs ⊆ ps) :
    depth e t s xs * (v s - v (s+1)) + price (residual w v t (s+1)) xs ≤
      price (residual w v t s) xs := by
  have dec := mono s (s+1) (by omega)
  induction xs with
  | nil => simp [depth, price]
  | cons a xs ih =>
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    simp only [depth, price, List.map_cons, List.sum_cons, Nat.add_mul] at tail ⊢
    unfold residual at *
    split
    next hit =>
      have h := hv.2 s hs a (sub (by simp)) hit.1 hit.2
      have le := mono (s+1) (a.1+t+1) (by omega)
      rw [Nat.one_mul]
      omega
    next =>
      rw [Nat.zero_mul]
      omega

theorem charge_suffix {ps w e t v} (hv : Potential ps w e t v)
    (mono : ∀ i j, i ≤ j → v j ≤ v i)
    {xs : List Point} (sub : xs ⊆ ps) {d : Nat} {s : Int}
    (multi : ∀ i, s ≤ i → i ≤ e+t → d ≤ depth e t i xs) :
    d * v s ≤ price (residual w v t s) xs := by
  by_cases done : e+t < s
  · simp [hv.1 s done]
  have tail := charge_suffix hv mono sub (s := s+1) (d := d)
    (fun i lo hi => multi i (by omega) hi)
  have step := charge_step hv mono (s := s) (by omega) sub
  have bound := Nat.mul_le_mul_right (v s - v (s+1)) (multi s (by omega) (by omega))
  have eq := congrArg (d * ·) (Nat.sub_add_cancel (mono s (s+1) (by omega)))
  rw [Nat.mul_add] at eq
  omega
termination_by (e+t+1-s).toNat
decreasing_by omega

/-- Clearing denominators of a fractional cover preserves every integral lower bound. -/
theorem multicover_bound {ps : List Point} {w e t k}
    (lower : ∀ ys ⊆ ps, Covers e t ys → k ≤ price w ys)
    {xs : List Point} (sub : xs ⊆ ps) {d : Nat}
    (multi : ∀ i, 0 ≤ i → i ≤ e+t → d ≤ depth e t i xs) :
    d * k ≤ price w xs := by
  obtain ⟨v,hv,rfl,mono⟩ := (monotone_price_duality ps w e t k).mp lower
  apply Nat.le_trans (charge_suffix hv mono sub multi)
  clear multi sub
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [price, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Nat.min_le_left _ _) ih

/-- A single menu drawn from the given multicover costs at most its average. -/
theorem round_multicover (xs : List Point) (w : Point → Nat) {e t : Int}
    {d : Nat} (pos : 0 < d)
    (multi : ∀ i, 0 ≤ i → i ≤ e+t → d ≤ depth e t i xs) :
    ∃ ys ⊆ xs, Covers e t ys ∧ price w ys ≤ price w xs / d := by
  apply Classical.byContradiction
  intro fail
  have lower : ∀ ys ⊆ xs, Covers e t ys → price w xs / d + 1 ≤ price w ys := by
    intro ys sub cov
    have h : ¬ price w ys ≤ price w xs / d := fun le => fail ⟨ys,sub,cov,le⟩
    omega
  have h := multicover_bound lower (xs := xs) (fun _ h => h) multi
  rw [Nat.mul_comm] at h
  have := (Nat.le_div_iff_mul_le pos).mpr h
  omega

end Pebbling.Layer.Stable

namespace Pebbling.Layer.Stable

/-- Cover precisely the obligations strictly before the start of a. -/
def Before (e t : Int) (a : Point) (xs : List Point) : Prop :=
  ∀ i : Int, 0 ≤ i → i ≤ e+t → i < e-a.2 →
    ∃ b ∈ xs, i ≤ b.1+t ∧ e ≤ b.2+i

private theorem split_price (w : Point → Nat) (p : Point → Bool) (xs : List Point) :
    price w (xs.filter p) + price w (xs.filter (fun b => !p b)) = price w xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases h : p b <;> simp [h, price] at ih ⊢ <;> omega

/-- A mandatory point can be redundant. Otherwise a split private to it
separates the remaining purchases into two disjoint lists. -/
theorem mandatory_iff (ps : List Point) (w : Point → Nat) (e t : Int)
    {a : Point} (ha : a ∈ ps) (budget : Nat) :
    (∃ xs ⊆ ps, a ∈ xs ∧ Covers e t xs ∧ price w xs ≤ budget) ↔
    (∃ xs ⊆ ps, Covers e t xs ∧ w a + price w xs ≤ budget) ∨
    (∃ l ⊆ ps, ∃ r ⊆ ps, Before e t a l ∧ Suffix e t (a.1+t+1) r ∧
      w a + price w l + price w r ≤ budget) := by
  constructor
  · rintro ⟨xs,sub,mem,cov,cost⟩
    obtain ⟨us,vs,rfl⟩ := List.append_of_mem mem
    let ys := us ++ vs
    have rest : ys ⊆ ps := by
      intro b hb
      apply sub
      simp [ys] at hb ⊢
      exact hb.imp_right Or.inr
    have paid : w a + price w ys ≤ budget := by
      simp [ys, price] at cost ⊢
      omega
    by_cases full : Covers e t ys
    · exact Or.inl ⟨ys,rest,full,paid⟩
    have gap : ∃ s : Int, 0 ≤ s ∧ s ≤ e+t ∧
        ¬ ∃ b ∈ ys, s ≤ b.1+t ∧ e ≤ b.2+s := by
      apply Classical.byContradiction
      intro no
      apply full
      intro s lo hi
      exact Classical.byContradiction fun miss => no ⟨s,lo,hi,miss⟩
    obtain ⟨s,lo,hi,miss⟩ := gap
    have casesMem (b : Point) (h : b ∈ us ++ a :: vs) : b = a ∨ b ∈ ys := by
      simp [ys] at h ⊢
      exact h.elim (fun u => Or.inr (Or.inl u)) (Or.imp_right Or.inr)
    obtain ⟨b,hb,x,y⟩ := cov s lo hi
    rcases casesMem b hb with rfl | h
    case inr => exact False.elim (miss ⟨b,h,x,y⟩)
    let p := fun c : Point => decide (c.1+t < s)
    right
    refine ⟨ys.filter p, fun _ h => rest (List.mem_filter.mp h).1,
      ys.filter (fun c => !p c), fun _ h => rest (List.mem_filter.mp h).1, ?_, ?_, ?_⟩
    · intro i u v early
      obtain ⟨c,hc,m,n⟩ := cov i u v
      rcases casesMem c hc with eq | h
      · subst c; omega
      have lt : c.1+t < s := by
        by_cases z : s ≤ c.1+t
        · exact False.elim (miss ⟨c,h,z,by omega⟩)
        omega
      exact ⟨c,List.mem_filter.mpr ⟨h,by simp [p,lt]⟩,m,n⟩
    · intro i u v
      obtain ⟨c,hc,m,n⟩ := cov i (by omega) v
      rcases casesMem c hc with eq | h
      · subst c; omega
      exact ⟨c,List.mem_filter.mpr ⟨h,by simp [p]; omega⟩,m,n⟩
    · have := split_price w p ys
      omega
  · rintro (⟨xs,sub,cov,cost⟩ | ⟨l,sl,r,sr,left,right,cost⟩)
    · refine ⟨a::xs,List.cons_subset.mpr ⟨ha,sub⟩,by simp,?_,by simpa [price]⟩
      intro i lo hi
      obtain ⟨b,hb,x,y⟩ := cov i lo hi
      exact ⟨b,by simp [hb],x,y⟩
    · refine ⟨a::(l++r),List.cons_subset.mpr ⟨ha,List.append_subset.mpr ⟨sl,sr⟩⟩,
        by simp,?_,by simp [price] at cost ⊢; omega⟩
      intro i lo hi
      by_cases early : i < e-a.2
      · obtain ⟨b,hb,x,y⟩ := left i lo hi early
        exact ⟨b,by simp [hb],x,y⟩
      by_cases late : a.1+t < i
      · obtain ⟨b,hb,x,y⟩ := right i (by omega) hi
        exact ⟨b,by simp [hb],x,y⟩
      exact ⟨a,by simp,by omega,by omega⟩

/-- Two exclusive ends of coverage, with the shorter one first.
Input choices are in decreasing order of second coordinate. -/
def Backup (e t : Int) : List Point → Int → Int → Prop
  | [], l, _ => e+t < l
  | a :: xs, l, h =>
    (e+t < l ∨ e ≤ a.2+l) ∧
    Backup e t xs (min h (max l (a.1+t+1))) (max h (a.1+t+1))

def outstanding (i l h : Int) : Nat :=
  (if l ≤ i then 1 else 0) + (if h ≤ i then 1 else 0)

private theorem update_ends (i l h r : Int) (ord : l ≤ h) (n : Nat) :
    outstanding i (min h (max l r)) (max h r) ≤ n ↔
    outstanding i l h ≤ (if l ≤ i ∧ i < r then 1 else 0) + n := by
  unfold outstanding
  repeat' split
  all_goals omega

theorem backup_spec (e t : Int) (xs : List Point)
    (sorted : xs.Pairwise (fun a b => b.2 ≤ a.2)) (l h : Int)
    (lo : 0 ≤ l) (ord : l ≤ h) :
    Backup e t xs l h ↔
      ∀ i : Int, 0 ≤ i → i ≤ e+t → outstanding i l h ≤ depth e t i xs := by
  induction xs generalizing l h with
  | nil =>
    simp only [Backup, depth, price, List.map_nil, List.sum_nil]
    constructor
    · intro done i u v
      simp [outstanding, show ¬ l ≤ i by omega, show ¬ h ≤ i by omega]
    · intro ok
      apply Classical.byContradiction
      intro bad
      have := ok l lo (by omega)
      simp [outstanding] at this
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rw [Backup, ih rest _ _ (by omega) (by omega)]
    simp only [update_ends _ _ _ _ ord]
    have step (i : Int) : depth e t i (a::xs) =
        (if i ≤ a.1+t ∧ e ≤ a.2+i then 1 else 0) + depth e t i xs := by
      simp [depth, price]
    constructor
    · rintro ⟨gate,ok⟩ i u v
      rw [step]
      specialize ok i u v
      split at ok <;> split <;> omega
    · intro ok
      constructor
      · by_cases done : e+t < l
        · exact Or.inl done
        right
        by_cases starts : e ≤ a.2+l
        · exact starts
        have zero : depth e t l (a::xs) = 0 := by
          unfold depth price
          have aux (ys : List Point) (all : ∀ b ∈ ys, b.2 ≤ a.2) :
              (ys.map (fun b => if l ≤ b.1+t ∧ e ≤ b.2+l then (1:Nat) else 0)).sum = 0 := by
            induction ys with
            | nil => rfl
            | cons b ys ind =>
              have := all b (by simp)
              simp [show ¬ e ≤ b.2+l by omega, ind (fun c hc => all c (by simp [hc]))]
          apply aux
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Int.le_refl _
          · exact first b hb
        have := ok l lo (by omega)
        rw [zero] at this
        simp [outstanding] at this
      · intro i u v
        specialize ok i u v
        rw [step] at ok
        by_cases early : i < l
        · simp [outstanding, show ¬ l ≤ i by omega, show ¬ h ≤ i by omega]
        split at ok <;> split <;> omega

theorem backup_iff (e t : Int) (xs : List Point)
    (sorted : xs.Pairwise (fun a b => b.2 ≤ a.2)) :
    Backup e t xs 0 0 ↔ ∀ i : Int, 0 ≤ i → i ≤ e+t → 2 ≤ depth e t i xs := by
  rw [backup_spec e t xs sorted 0 0 (by decide) (by decide)]
  constructor <;> intro ok i u v <;> simpa [outstanding,u] using ok i u v

end Pebbling.Layer.Stable
