import GraphRouting

namespace Pebbling.Token.Graph

/-- One vertex label per pebble, with repetitions. -/
def piles (xs : List Nat) : Board := fun v => xs.count v
def pairs (xs : List Nat) : Board := add (piles xs) (piles xs)

theorem piles_cons (x xs) : piles (x::xs) = add (unit x) (piles xs) := by
  funext i
  simp only [piles,List.count_cons,beq_iff_eq,add,unit]
  grind

theorem split_pairs {xs vs : List Nat} (h : xs ⊆ vs) :
    ∃ ps os : List Nat, ps ⊆ vs ∧ os ⊆ vs ∧ os.Nodup ∧
      xs.length = 2*ps.length + os.length ∧ piles xs = add (pairs ps) (piles os) := by
  induction xs with
  | nil => exact ⟨[],[],h,h,by simp,rfl,by funext i; simp [piles,pairs,add]⟩
  | cons x xs ih =>
    obtain ⟨ps,os,p,o,u,l,e⟩ := ih (by intro i hi; exact h (by simp [hi]))
    have hx : x ∈ vs := h (by simp)
    rw [piles_cons,e,List.length_cons]
    by_cases a : x ∈ os
    · obtain ⟨s,t,rfl⟩ := List.append_of_mem a
      have q : (s ++ x::t).Perm (x::(s++t)) := List.perm_middle
      have b := q.symm.subset.trans o
      refine ⟨x::ps,s++t,by simp [hx,p],?_,(List.nodup_cons.mp (q.nodup_iff.mp u)).2,?_,?_⟩
      · intro i hi
        exact b (by simp [hi])
      · simp only [List.length_append,List.length_cons] at *
        omega
      · rw [show piles (s ++ x::t) = piles (x::(s++t)) from funext q.count_eq]
        unfold pairs
        rw [piles_cons,piles_cons]
        funext i
        simp only [add]
        omega
    · refine ⟨ps,x::os,p,by simp [hx,o],List.nodup_cons.mpr ⟨a,u⟩,by simp; omega,?_⟩
      rw [piles_cons,swap]

variable {adj : Nat → Nat → Prop} {r : Nat}

theorem bank {ps : List Nat} (h : ∀ x ∈ ps, adj x r) :
    ∃ b, Reach adj (pairs ps) b ∧ ps.length ≤ b r := by
  induction ps with
  | nil => exact ⟨_,.refl _,Nat.zero_le _⟩
  | cons x ps ih =>
    obtain ⟨b,m,l⟩ := ih (fun i a => h i (by simp [a]))
    refine ⟨_,.trans (castReach (.step (a := pairs ps) (h x (by simp))) ?_ rfl)
      (frame m (unit r)),?_⟩
    · unfold pairs
      rw [piles_cons]
      funext i
      simp only [add]
      omega
    · simp [add,unit]; omega

theorem packets {ps os : List Nat} {mask : Nat → List Nat}
    (f : ∀ x ∈ ps, ∀ v ∈ mask x, adj x v ∧ adj v r)
    (g : ∀ v ∈ os, adj v r) :
    Supply adj r (ps.map mask ++ os.map (fun v => [v])) (add (pairs ps) (piles os)) := by
  induction ps with
  | nil =>
    rw [show add (pairs []) (piles os) = piles os by funext i; simp [pairs,piles,add]]
    induction os with
    | nil => exact .nil
    | cons v os ih =>
      rw [piles_cons]
      exact .cons (middle (g v (by simp))) (ih (fun i a => g i (by simp [a])))
  | cons x ps ih =>
    rw [show add (pairs (x::ps)) (piles os) =
        add (add (unit x) (unit x)) (add (pairs ps) (piles os)) by
          unfold pairs
          rw [piles_cons]
          funext i
          simp only [add]
          omega]
    exact .cons (far (f x (by simp))) (ih (fun i a => f i (by simp [a])))

/-- Deliver k+1 pebbles from arbitrary middle and far placements.
The reserve can include stock already at the target. -/
theorem placement {vs fs mid src : List Nat} {mask : Nat → List Nat} {p k : Nat}
    (hm : mid ⊆ vs) (hf : src ⊆ fs) (near : ∀ v ∈ vs, adj v r)
    (paths : ∀ x ∈ fs, ∀ v ∈ mask x, adj x v ∧ v ∈ vs)
    (pos : 1 ≤ p) (width : ∀ x ∈ fs, (mask x).Nodup ∧ p+1 ≤ (mask x).length)
    (large : fs.length + vs.length + max (2*k) (4*k+1-p) < mid.length + src.length)
    (reserve : Board) :
    ∃ b, Reach adj (add reserve (add (piles mid) (piles src))) b ∧ reserve r + k < b r := by
  obtain ⟨ms,os,m,o,u,l,e⟩ := split_pairs hm
  obtain ⟨ps,ds,f,d,z,j,a⟩ := split_pairs hf
  obtain ⟨b,moves,c⟩ := bank (fun x h => near x (m h) : ∀ x ∈ ms, adj x r)
  let keep := add reserve (piles ds)
  let tokens := add (pairs ps) (piles os)
  have start : Reach adj (add reserve (add (piles mid) (piles src)))
      (add (add keep b) tokens) := by
    apply castReach (frame moves (add keep tokens)) <;>
      funext i <;> simp only [e,a,keep,tokens,add] <;> omega
  have credit : reserve r + ms.length ≤ add keep b r := by
    simp only [keep,add]
    omega
  by_cases won : k < ms.length
  · exact ⟨_,start,by simp only [add] at *; omega⟩
  have supply := packets (mask := mask) (ps := ps) (os := os) (adj := adj) (r := r)
    (fun x h v hv => ⟨(paths x (f h) v hv).1,near v (paths x (f h) v hv).2⟩)
    (fun v h => near v (o h))
  obtain ⟨out,route,score⟩ := quota (k := k-ms.length) supply pos u o
    (by
      intro t ht v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact (paths x (f hx) v hv).2)
    (by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact width x (f hx))
    (by
      rw [List.length_map]
      have := z.length_le_of_subset d
      omega) (add keep b)
  exact ⟨_,.trans start route,by omega⟩

end Pebbling.Token.Graph
