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

end Pebbling.Token
