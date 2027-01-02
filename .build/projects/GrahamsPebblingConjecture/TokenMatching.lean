import Init

namespace Pebbling.Token

abbrev Masks := List (List Nat)

/-- Process the head token after the tail. The ledger contains exactly
the exits with an unpaired arrival. Tokens may be processed in any order. -/
inductive Route : Masks → Nat → List Nat → Prop
  | empty : Route [] 0 []
  | miss {m ms n v vs} : v ∈ m → v ∉ vs → Route ms n vs →
      Route (m::ms) n (v::vs)
  | hit {m ms n v a b} : v ∈ m → Route ms n (a ++ v::b) →
      Route (m::ms) (n+1) (a ++ b)
  | reorder {ms ts n vs} : ms.Perm ts → Route ts n vs → Route ms n vs

/-- A matching leaves the masks rs uncovered. -/
inductive Matching : Masks → Nat → Masks → Prop
  | none (rs) : Matching rs 0 rs
  | pair {m l ms n rs v} : v ∈ m → v ∈ l → Matching ms n rs →
      Matching (m::l::ms) (n+1) rs
  | reorder {ms ts n rs} : ms.Perm ts → Matching ts n rs → Matching ms n rs

theorem Matching.size {ms n rs} (h : Matching ms n rs) :
    ms.length = 2*n + rs.length := by
  induction h with
  | none => simp
  | pair => simp only [List.length_cons]; omega
  | reorder p _ ih => exact p.length_eq.trans ih

theorem Matching.extend {ms n rs} (h : Matching ms n rs) (xs : Masks) :
    Matching (xs ++ ms) n (xs ++ rs) := by
  induction h with
  | none => exact .none _
  | pair a b _ ih =>
    exact .reorder (List.perm_middle.trans (.cons _ List.perm_middle)) (.pair a b ih)
  | reorder p _ ih => exact .reorder (p.append_left xs) ih

theorem Matching.join {ms n rs} (h : Matching ms n rs)
    {k ts} (g : Matching rs k ts) : Matching ms (k+n) ts := by
  induction h with
  | none => exact g
  | pair a b _ ih => exact .pair a b (ih g)
  | reorder p _ ih => exact .reorder p (ih g)

inductive Ledger : Masks → List Nat → Prop
  | empty : Ledger [] []
  | push {m ms v vs} : v ∈ m → Ledger ms vs → Ledger (m::ms) (v::vs)

theorem Ledger.take {ms a b v} (h : Ledger ms (a ++ v::b)) :
    ∃ m ts, ms.Perm (m::ts) ∧ v ∈ m ∧ Ledger ts (a ++ b) := by
  induction a generalizing ms with
  | nil =>
    cases h with
    | push p q => exact ⟨_,_,.refl _,p,q⟩
  | cons w a ih =>
    cases h with
    | push p q =>
      obtain ⟨m,ts,e,u,t⟩ := ih q
      exact ⟨m,_,(.cons _ e : List.Perm _ _).trans (.swap _ _ _),u,.push p t⟩

theorem Route.extract {ms n vs} (r : Route ms n vs) :
    ∃ rs, Matching ms n rs ∧ Ledger rs vs := by
  induction r with
  | empty => exact ⟨[],.none _,.empty⟩
  | reorder p _ ih =>
    obtain ⟨rs,h,l⟩ := ih
    exact ⟨rs,.reorder p h,l⟩
  | @miss m _ _ _ _ p _ _ ih =>
    obtain ⟨rs,h,l⟩ := ih
    exact ⟨_,h.extend [m],.push p l⟩
  | @hit m _ _ _ _ _ p _ ih =>
    obtain ⟨rs,h,l⟩ := ih
    obtain ⟨t,ts,e,u,g⟩ := l.take
    refine ⟨ts,?_,g⟩
    rw [Nat.add_comm]
    exact (h.extend [m]).join (k := 1)
      (.reorder (.cons m e) (.pair p u (.none _)))

theorem Route.unique {ms n vs} (r : Route ms n vs) : vs.Nodup := by
  induction r with
  | empty => simp
  | miss _ h _ ih => exact List.nodup_cons.mpr ⟨h,ih⟩
  | hit _ _ ih =>
    exact (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp ih)).2
  | reorder _ _ ih => exact ih

def Live (ms : Masks) := ∀ m ∈ ms, ∃ v, v ∈ m

theorem feasible (ms : Masks) (ok : Live ms) : ∃ n vs, Route ms n vs := by
  induction ms with
  | nil => exact ⟨_,_,.empty⟩
  | cons m ms ih =>
    obtain ⟨v,h⟩ := ok m (by simp)
    obtain ⟨n,vs,r⟩ := ih (fun t ht => ok t (by simp [ht]))
    by_cases p : v ∈ vs
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp p
      exact ⟨_,_,.hit h r⟩
    exact ⟨_,_,.miss h p r⟩

theorem Matching.realize {ms n rs} (h : Matching ms n rs) (ok : Live ms) :
    ∃ k vs, Route ms k vs ∧ n ≤ k := by
  induction h with
  | none =>
    obtain ⟨k,vs,r⟩ := feasible _ ok
    exact ⟨_,_,r,Nat.zero_le _⟩
  | reorder p _ ih =>
    obtain ⟨k,vs,r,b⟩ := ih (fun m hm => ok m (p.mem_iff.mpr hm))
    exact ⟨_,_,.reorder p r,b⟩
  | @pair m l ms n rs v a b _ ih =>
    obtain ⟨k,vs,r,bound⟩ := ih (fun t ht => ok t (by simp [ht]))
    by_cases hit : v ∈ vs
    · obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp hit
      have fresh := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp r.unique)).1
      exact ⟨_,_,.miss a fresh (.hit b r),Nat.succ_le_succ bound⟩
    exact ⟨_,_,.hit (a := []) a (.miss b hit r),Nat.succ_le_succ bound⟩

theorem exact_quota (ms : Masks) (ok : Live ms) (q : Nat) :
    (∃ n vs, Route ms n vs ∧ q ≤ n) ↔ (∃ n rs, Matching ms n rs ∧ q ≤ n) := by
  constructor
  · rintro ⟨n,vs,r,b⟩
    obtain ⟨rs,h,_⟩ := r.extract
    exact ⟨_,_,h,b⟩
  · rintro ⟨n,rs,h,b⟩
    obtain ⟨k,vs,r,c⟩ := h.realize ok
    exact ⟨_,_,r,Nat.le_trans b c⟩

/-- Saturate by adding pairs until the remaining masks are disjoint. -/
theorem saturate (ms : Masks) (simple : ∀ m ∈ ms, m.Nodup) :
    ∃ n rs, Matching ms n rs ∧ rs.flatten.Nodup := by
  induction ms with
  | nil => exact ⟨_,_,.none [],by simp⟩
  | cons m ms ih =>
    obtain ⟨n,rs,h,u⟩ := ih (fun l hl => simple l (by simp [hl]))
    have ext : Matching (m::ms) n (m::rs) := h.extend [m]
    by_cases hit : ∃ v ∈ m, v ∈ rs.flatten
    · obtain ⟨v,a,b⟩ := hit
      obtain ⟨l,c,d⟩ := List.mem_flatten.mp b
      obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp c
      have p : (x ++ l::y).Perm (l::(x++y)) := List.perm_middle
      have g : Matching (m::(x ++ l::y)) 1 (x++y) :=
        .reorder (.cons _ p) (.pair a d (.none _))
      have fresh := p.flatten.nodup_iff.mp u
      rw [List.flatten_cons] at fresh
      exact ⟨_,_,ext.join g,(List.nodup_append.mp fresh).2.1⟩
    refine ⟨_,_,ext,?_⟩
    rw [List.flatten_cons]
    exact List.nodup_append.mpr ⟨simple _ (by simp),u,
      fun v a w b e => hit ⟨v,a,e.symm ▸ b⟩⟩

def Inside (vs : List Nat) (ms : Masks) := ∀ m ∈ ms, m ⊆ vs

theorem Matching.residual {ms n rs} (h : Matching ms n rs) :
    rs ⊆ ms ∧ ∃ removed, ms.Perm (removed ++ rs) ∧ removed.length = 2*n := by
  induction h with
  | none => exact ⟨fun _ a => a,[],.refl _,rfl⟩
  | reorder p _ ih =>
    obtain ⟨s,x,e,l⟩ := ih
    exact ⟨fun _ a => p.symm.subset (s a),x,p.trans e,l⟩
  | @pair m l ms n rs v _ _ _ ih =>
    obtain ⟨s,x,e,len⟩ := ih
    exact ⟨fun _ a => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s a)),
      m::l::x,.cons _ (.cons _ e),by simp only [List.length_cons]; omega⟩

def weight (d : Nat) (ms : Masks) :=
  (ms.map (fun m => min d m.length)).sum

theorem weight_bound (d : Nat) (ms : Masks) :
    weight d ms ≤ d*ms.length ∧ weight d ms ≤ ms.flatten.length := by
  induction ms with
  | nil => simp [weight]
  | cons m ms ih =>
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
      List.flatten_cons,List.length_append] at *
    omega

theorem weight_perm {a b : Masks} (p : a.Perm b) (d : Nat) :
    weight d a = weight d b := by
  induction p with
  | nil => rfl
  | trans _ _ h g => exact h.trans g
  | cons | swap => simp only [weight,List.map_cons,List.sum_cons] at *; omega

/-- Every cap gives a lower bound on the same attainable score. -/
theorem capped (vs : List Nat) (ms : Masks) (simple : ∀ m ∈ ms, m.Nodup)
    (inside : Inside vs ms) (live : Live ms) :
    ∃ k ledger, Route ms k ledger ∧ ∀ d, weight d ms ≤ vs.length + d*(2*k) := by
  obtain ⟨n,rs,h,u⟩ := saturate ms simple
  obtain ⟨k,l,r,b⟩ := h.realize live
  obtain ⟨s,x,e,len⟩ := h.residual
  have space := u.length_le_of_subset (l₂ := vs) (by
    intro v hv
    obtain ⟨m,a,c⟩ := List.mem_flatten.mp hv
    exact inside m (s a) c)
  refine ⟨_,_,r,fun d => ?_⟩
  have cost := (weight_bound d x).1
  rw [len] at cost
  have := Nat.mul_le_mul_left d (show 2*n ≤ 2*k by omega)
  have := (weight_bound d rs).2
  rw [weight_perm e]
  simp only [weight,List.map_append,List.sum_append] at *
  omega
theorem prefer_hits (vs odds : List Nat) (ms : Masks) (p : Nat)
    (init : odds.Nodup) (sub : odds ⊆ vs) (inside : Inside vs ms)
    (wide : ∀ m ∈ ms, m.Nodup ∧ p+1 ≤ m.length) :
    ∃ k l, Route (ms ++ odds.map (fun v => [v])) k l ∧ l ⊆ vs ∧
      l.length + min p ms.length ≤ vs.length ∧
      ms.length + odds.length = 2*k + l.length := by
  induction ms with
  | nil =>
    have start : Route (odds.map (fun v => [v])) 0 odds := by
      clear sub
      induction odds with
      | nil => exact .empty
      | cons v os ih =>
        obtain ⟨a,b⟩ := List.nodup_cons.mp init
        exact .miss (by simp) a (ih b)
    exact ⟨_,_,start,sub,by simpa using init.length_le_of_subset sub,by simp⟩
  | cons m ms ih =>
    obtain ⟨k,l,r,s,h,e⟩ := ih (fun x a => inside x (by simp [a]))
      (fun x a => wide x (by simp [a]))
    obtain ⟨u,w⟩ := wide m (by simp)
    have sm := inside m (by simp)
    by_cases hit : ∃ v ∈ m, v ∈ l
    · obtain ⟨v,a,b⟩ := hit
      obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp b
      refine ⟨_,_,.hit a r,?_,?_,?_⟩
      · intro i hi
        apply s
        simp at hi ⊢
        grind
      all_goals simp only [List.length_append,List.length_cons] at *; omega
    have fresh : (m ++ l).Nodup := List.nodup_append.mpr
      ⟨u,r.unique,fun v a z b eq => hit ⟨v,a,eq.symm ▸ b⟩⟩
    have space := fresh.length_le_of_subset (l₂ := vs) (by
      intro i hi
      exact (List.mem_append.mp hi).elim (fun a => sm a) (fun a => s a))
    obtain ⟨v,a⟩ : ∃ v, v ∈ m := by cases m with
      | nil => simp at w
      | cons => simp
    refine ⟨_,_,.miss a (fun b => hit ⟨v,a,b⟩) r,?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|b
      · exact sm a
      exact s b
    all_goals simp only [List.length_append,List.length_cons] at *; omega

/-- Initial middle pairs and root stock have already been banked.
Each remaining odd pile contributes a singleton token. -/
theorem exit_quota (vs odds : List Nat) (ms : Masks) (p k : Nat)
    (pos : 1 ≤ p) (init : odds.Nodup) (sub : odds ⊆ vs) (inside : Inside vs ms)
    (wide : ∀ m ∈ ms, m.Nodup ∧ p+1 ≤ m.length)
    (large : vs.length + max (2*k) (4*k+1-p) < odds.length + 2*ms.length) :
    ∃ n l, Route (ms ++ odds.map (fun v => [v])) n l ∧ k < n := by
  obtain ⟨n,l,r,_,h,e⟩ := prefer_hits vs odds ms p init sub inside wide
  by_cases win : k < n
  · exact ⟨_,_,r,win⟩
  have many : 2*k+1 ≤ ms.length := by omega
  let ts := ms ++ odds.map (fun v => [v])
  have valid : ∀ m ∈ ts, m.Nodup ∧ m ⊆ vs ∧ 1 ≤ m.length := by
    intro m a
    rcases List.mem_append.mp a with b|b
    · obtain ⟨u,c⟩ := wide m b
      exact ⟨u,inside m b,by omega⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp b
    exact ⟨by simp,by simpa using sub hv,by simp⟩
  obtain ⟨g,z,t,b⟩ := capped vs ts (fun m a => (valid m a).1)
    (fun m a => (valid m a).2.1) (by
      intro m a
      have := (valid m a).2.2
      cases m with
      | nil => simp at this
      | cons => simp)
  refine ⟨_,_,t,?_⟩
  have val : weight (p+1) ts = (p+1)*ms.length + odds.length := by
    have f : weight (p+1) ms = (p+1)*ms.length := by
      suffices ∀ xs : Masks, (∀ m ∈ xs, m.Nodup ∧ p+1 ≤ m.length) → weight (p+1) xs = (p+1)*xs.length from this ms wide
      intro xs
      induction xs with
      | nil => simp [weight]
      | cons m ms ih =>
        intro wide
        have a := ih (fun x b => wide x (by simp [b]))
        have c := (wide m (by simp)).2
        simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
          Nat.min_eq_left c] at *
        omega
    have ones (os : List Nat) : weight (p+1) (os.map (fun v => [v])) = os.length := by
      induction os with
      | nil => rfl
      | cons v os ih =>
        simp only [weight,List.map_cons,List.sum_cons,List.length_cons,List.length_nil] at *
        omega
    have o := ones odds
    simp only [ts,weight,List.map_append,List.sum_append] at f o ⊢
    omega
  have cap := b (p+1)
  apply Classical.byContradiction
  intro bad
  have lower := Nat.mul_le_mul_left (p+1) (show 2*g ≤ 2*k by omega)
  have extra := Nat.mul_le_mul_right (ms.length-(2*k+1)) (show 2 ≤ p+1 by omega)
  rw [Nat.mul_sub (p+1),Nat.mul_add (p+1) (2*k) 1,Nat.mul_one,Nat.mul_sub 2] at extra
  have base := Nat.mul_le_mul_left (p+1) many
  rw [Nat.mul_add (p+1) (2*k) 1,Nat.mul_one] at base
  omega
end Pebbling.Token
