import MenuDeficit

namespace Pebbling.Layer.Stable

def Fits (e t : Int) (xs : List Point) (ss : List Int) : Prop :=
  ∀ i, i ≤ e+t → demand i ss ≤ depth e t i xs

/-- Process in decreasing priority, recording starts in reverse order. -/
inductive Admit (e t : Int) (xs : List Point) :
    List Int → List Int → Nat → Prop where
  | empty : Admit e t xs [] [] 0
  | keep {ss ys k s} : Admit e t xs ss ys k → Fits e t xs (s :: ys) →
      Admit e t xs (s :: ss) (s :: ys) k
  | reject {ss ys k s} : Admit e t xs ss ys k → ¬ Fits e t xs (s :: ys) →
      Admit e t xs (s :: ss) ys (k+1)

variable {e t : Int} {xs : List Point} {ss ys : List Int} {k : Nat}

private theorem step (i s : Int) (l : List Int) :
    demand i (s :: l) = (if s ≤ i then 1 else 0) + demand i l := rfl

theorem Admit.invariant (h : Admit e t xs ss ys k) :
    Fits e t xs ys ∧
    ((ss = ys ∧ k = 0) ∨ ∃ i, i ≤ e+t ∧ demand i ys = depth e t i xs ∧
      ∀ j, i ≤ j → demand j ss = demand j ys + k) := by
  induction h with
  | empty => exact ⟨fun _ _ => Nat.zero_le _, Or.inl ⟨rfl,rfl⟩⟩
  | @keep ss ys k s _ fits ih =>
    refine ⟨fits, ?_⟩
    rcases ih.2 with ⟨rfl,hk⟩ | ⟨i,hi,tight,eq⟩
    · exact Or.inl ⟨rfl,hk⟩
    · refine Or.inr ⟨i,hi,?_,fun j hj => ?_⟩
      · have := fits i hi
        rw [step] at this ⊢
        omega
      · rw [step,step,eq j hj]; omega
  | @reject ss ys k s _ fails ih =>
    obtain ⟨fits,peak⟩ := ih
    have ex : ∃ i, i ≤ e+t ∧ s ≤ i ∧ demand i ys = depth e t i xs := by
      apply Classical.byContradiction
      intro no
      apply fails
      intro i hi
      have := fits i hi
      rw [step]
      split
      · next hs =>
        have ne : demand i ys ≠ depth e t i xs := fun eq => no ⟨i,hi,hs,eq⟩
        omega
      · omega
    obtain ⟨i,hi,hs,ti⟩ := ex
    refine ⟨fits,Or.inr ?_⟩
    rcases peak with ⟨rfl,rfl⟩ | ⟨a,ha,ta,eq⟩
    · refine ⟨i,hi,ti,fun j hj => ?_⟩
      rw [step,ite_eq_left (by omega)]; omega
    · by_cases h : a ≤ i
      · refine ⟨i,hi,ti,fun j hj => ?_⟩
        rw [step,ite_eq_left (by omega),eq j (by omega)]; omega
      · refine ⟨a,ha,ta,fun j hj => ?_⟩
        rw [step,ite_eq_left (by omega),eq j (by omega)]; omega

theorem Admit.optimal (h : Admit e t xs ss ys k) {m : Nat}
    (alt : CanSkip e t xs ss m) : k ≤ m := by
  rcases h.invariant.2 with ⟨_,zero⟩ | ⟨i,hi,tight,eq⟩
  · omega
  · have b := alt.bound i hi
    have := eq i (Int.le_refl _)
    omega

theorem Admit.attains (h : Admit e t xs ss ys k) : CanSkip e t xs ss k := by
  have parts : ∃ lost : List Int, lost.length = k ∧ (ys ++ lost).Perm ss := by
    induction h with
    | empty => exact ⟨[],rfl,.nil⟩
    | keep _ _ ih =>
      obtain ⟨l,len,p⟩ := ih
      exact ⟨l,len,p.cons _⟩
    | @reject ss ys k s _ _ ih =>
      obtain ⟨l,len,p⟩ := ih
      exact ⟨s :: l,by simp [len],List.perm_middle.trans (p.cons s)⟩
  obtain ⟨jobs,u,p,q,ok⟩ := pack_suffixes e t xs ys h.invariant.1
  obtain ⟨lost,len,perm⟩ := parts
  exact ⟨jobs,u,lost,by omega,(p.append_right _).trans perm,q,ok⟩

theorem admit_exists (e t : Int) (xs : List Point) (ss : List Int) :
    ∃ ys k, Admit e t xs ss ys k := by
  induction ss with
  | nil => exact ⟨[],0,.empty⟩
  | cons s ss ih =>
    obtain ⟨ys,k,h⟩ := ih
    by_cases fits : Fits e t xs (s :: ys)
    · exact ⟨_,_,h.keep fits⟩
    · exact ⟨_,_,h.reject fits⟩

/-- Each row gives a reward gap and the two prefix rejection counts. -/
theorem weighted_loss_le (rows : List (Nat × Nat × Nat))
    (cert : ∀ r ∈ rows, ∃ starts kept,
      Admit e t xs starts kept r.2.1 ∧ CanSkip e t xs starts r.2.2) :
    (rows.map fun r => r.1 * r.2.1).sum ≤
    (rows.map fun r => r.1 * r.2.2).sum := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rows ih =>
    obtain ⟨_,_,h,alt⟩ := cert r (by simp)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.optimal alt))
      (ih (fun a ha => cert a (by simp [ha])))

end Pebbling.Layer.Stable

namespace Pebbling.Layer.Stable

/-- Newest request first. The floor is a lower bound on all rewards.
The Boolean selects greedy admission or unrestricted feasible decisions.
The last two indices count rejected requests and their total reward. -/
inductive Plan (e t : Int) (xs : List Point) (greedy : Bool) :
    Nat → List (Int × Nat) → List Int → Nat → Nat → Prop where
  | nil {b} : Plan e t xs greedy b [] [] 0 0
  | keep {b w s rs ys k c} : b ≤ w → Plan e t xs greedy w rs ys k c →
      Fits e t xs (s :: ys) →
      Plan e t xs greedy b ((s,w) :: rs) (s :: ys) k c
  | drop {b w s rs ys k c} : b ≤ w → Plan e t xs greedy w rs ys k c →
      (greedy = true → ¬ Fits e t xs (s :: ys)) →
      Plan e t xs greedy b ((s,w) :: rs) ys (k+1) (c+w)

variable {e t : Int} {xs : List Point} {b k c m d : Nat}
    {rs : List (Int × Nat)} {ys zs : List Int}

theorem Plan.admit (p : Plan e t xs true b rs ys k c) :
    Admit e t xs (rs.map Prod.fst) ys k := by
  induction p with
  | nil => exact .empty
  | keep _ _ ok ih => exact ih.keep ok
  | drop _ _ no ih => exact ih.reject (no rfl)

theorem Plan.feasible {g} (p : Plan e t xs g b rs ys k c) :
    Fits e t xs ys ∧ ∃ lost : List Int, lost.length = k ∧
      (ys ++ lost).Perm (rs.map Prod.fst) := by
  induction p with
  | nil => exact ⟨fun _ _ => Nat.zero_le _, [], rfl, .nil⟩
  | keep _ _ ok ih =>
    obtain ⟨_, l, h, perm⟩ := ih
    exact ⟨ok, l, h, perm.cons _⟩
  | @drop _ _ s _ _ _ _ _ _ _ ih =>
    obtain ⟨ok, l, h, perm⟩ := ih
    exact ⟨ok, s :: l, by simp [h], List.perm_middle.trans (perm.cons s)⟩

theorem Plan.count_le (p : Plan e t xs true b rs ys k c)
    (q : Plan e t xs false b rs zs m d) : k ≤ m := by
  obtain ⟨fit,l,len,perm⟩ := q.feasible
  obtain ⟨jobs,u,a,h,ok⟩ := pack_suffixes e t xs zs fit
  exact p.admit.optimal (m := m)
    ⟨jobs,u,l,by omega,(a.append_right _).trans perm,h,ok⟩

private theorem lowerFloor {w : Nat} (hw : b ≤ w) (hm : k ≤ m)
    (h : c + w*m ≤ d + w*k) : c + b*m ≤ d + b*k := by
  have a := Nat.mul_le_mul_right (m-k) hw
  rw [Nat.mul_sub, Nat.mul_sub] at a
  have := Nat.mul_le_mul_left b hm
  have := Nat.mul_le_mul_left w hm
  omega

/-- Greedy minimizes loss even after discounting every rejection by b. -/
theorem Plan.discounted (p : Plan e t xs true b rs ys k c)
    (q : Plan e t xs false b rs zs m d) : c + b*m ≤ d + b*k := by
  have cnt := p.count_le q
  induction p generalizing zs m d with
  | nil => cases q; simp
  | keep hw prev _ ih =>
    apply lowerFloor hw cnt
    cases q with
    | keep _ r _ => exact ih r (prev.count_le r)
    | drop _ r _ => have := ih r (prev.count_le r); rw [Nat.mul_succ]; omega
  | drop hw prev _ ih =>
    apply lowerFloor hw cnt
    cases q with
    | keep _ r _ => have := ih r (prev.count_le r); rw [Nat.mul_succ]; omega
    | drop _ r _ => have := ih r (prev.count_le r); rw [Nat.mul_succ,Nat.mul_succ]; omega

theorem Plan.optimal (p : Plan e t xs true 0 rs ys k c)
    (q : Plan e t xs false 0 rs zs m d) : c ≤ d := by
  simpa using p.discounted q

theorem Plan.greedy_exists (q : Plan e t xs false b rs zs m d) :
    ∃ ys k c, Plan e t xs true b rs ys k c := by
  induction q with
  | nil => exact ⟨_,_,_,.nil⟩
  | @keep _ _ s _ _ _ _ hw _ _ ih | @drop _ _ s _ _ _ _ hw _ _ ih =>
    obtain ⟨a,_,_,p⟩ := ih
    by_cases ok : Fits e t xs (s :: a)
    · exact ⟨_,_,_,p.keep hw ok⟩
    · exact ⟨_,_,_,p.drop hw (fun _ => ok)⟩

end Pebbling.Layer.Stable

namespace Pebbling.Layer.Stable

/-- Sorted in storage order, so the tail is processed first. -/
def Ordered (b : Nat) : List (Int × Nat) → Prop
  | [] => True
  | (_,w) :: rs => b ≤ w ∧ Ordered w rs

theorem optimal_plan (e t : Int) (xs : List Point)
    (rs : List (Int × Nat)) (sorted : Ordered 0 rs) :
    ∃ ys k c, Plan e t xs true 0 rs ys k c ∧
      CanSkip e t xs (rs.map Prod.fst) k ∧
      ∀ zs m d, Plan e t xs false 0 rs zs m d → k ≤ m ∧ c ≤ d := by
  have baseline : ∀ (l : List (Int × Nat)) (b : Nat), Ordered b l →
      ∃ m d, Plan e t xs false b l [] m d := by
    intro l
    induction l with
    | nil => exact fun _ _ => ⟨_,_,.nil⟩
    | cons a l ih =>
      intro b h
      obtain ⟨_,_,p⟩ := ih a.2 h.2
      exact ⟨_,_,p.drop h.1 (by simp)⟩
  obtain ⟨_,_,q⟩ := baseline rs 0 sorted
  obtain ⟨_,_,_,p⟩ := q.greedy_exists
  exact ⟨_,_,_,p,p.admit.attains,fun _ _ _ r => ⟨p.count_le r,p.optimal r⟩⟩

end Pebbling.Layer.Stable
