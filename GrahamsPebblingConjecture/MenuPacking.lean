import StableMenu

namespace Pebbling.Layer.Stable

def demand (i : Int) (ss : List Int) :=
  (ss.map fun s => if s ≤ i then 1 else 0 : List Nat).sum

private theorem hit_of_depth {xs : List Point} {e t s : Int}
    (h : 0 < depth e t s xs) :
    ∃ a ∈ xs, s ≤ a.1+t ∧ e ≤ a.2+s := by
  induction xs with
  | nil => simp [depth, price] at h
  | cons a xs ih =>
    by_cases hit : s ≤ a.1+t ∧ e ≤ a.2+s
    · exact ⟨a, by simp, hit⟩
    obtain ⟨b,hb,hb'⟩ := ih (by simpa [depth, price, hit] using h)
    exact ⟨b, by simp [hb], hb'⟩

/-- Each request needs an independent cover from its start onwards.
    A permutation of purchases certifies disjointness even with duplicates. -/
theorem pack_suffixes (e t : Int) (xs : List Point) (ss : List Int)
    (supply : ∀ i, i ≤ e+t → demand i ss ≤ depth e t i xs) :
    ∃ (jobs : List (Int × List Point)) (unused : List Point),
      (jobs.map Prod.fst).Perm ss ∧
      ((jobs.map Prod.snd).flatten ++ unused).Perm xs ∧
      ∀ j ∈ jobs, Suffix e t j.1 j.2 := by
  by_cases done : ∀ s ∈ ss, e+t < s
  · refine ⟨ss.map (fun s => (s, [])), xs, ?_, ?_, ?_⟩
    · simp [List.map_map, Function.comp_def]
    · have empty : (ss.map (fun _ => ([] : List Point))).flatten = [] := by
        clear done supply
        induction ss <;> simp_all
      simp [List.map_map, Function.comp_def, empty]
    · intro j hj i lo hi
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
      have := done s hs
      simp only at lo
      omega
  have ne : ss ≠ [] := by intro eq; simp [eq] at done
  let s := ss.min ne
  have first : ∀ u ∈ ss, s ≤ u := fun _ hu => List.min_le_of_mem hu
  have live : s ≤ e+t := by
    apply Classical.byContradiction
    intro h
    exact done fun u hu => by have := first u hu; omega
  obtain ⟨l,r,eq⟩ := List.append_of_mem (List.min_mem ne)
  have p : ss.Perm (s :: (l ++ r)) := eq ▸ List.perm_middle
  have count (i : Int) : demand i ss =
      (if s ≤ i then 1 else 0) + demand i (l ++ r) :=
    (p.map (fun u => if u ≤ i then 1 else 0 : Int → Nat)).sum_nat
  have pos := supply s live
  rw [count] at pos
  simp at pos
  obtain ⟨a,ha,hx,hy⟩ := hit_of_depth (xs := xs) (s := s) (e := e) (t := t) (by omega)
  obtain ⟨us,vs,hxs⟩ := List.append_of_mem ha
  rw [hxs] at supply ⊢
  let b := a.1+t+1
  have smaller : ∀ i, i ≤ e+t → demand i (b :: (l ++ r)) ≤ depth e t i (us ++ vs) := by
    intro i hi
    have old := supply i hi
    rw [count] at old
    have zero : i < s → demand i (l ++ r) = 0 := by
      intro lt
      have all : ∀ u ∈ l ++ r, i < u := fun u hu =>
        Int.lt_of_lt_of_le lt (first u (p.mem_iff.mpr (by simp [hu])))
      generalize l ++ r = rest at all ⊢
      clear old
      induction rest with
      | nil => rfl
      | cons u rest ih =>
        have h := all u (by simp)
        have tail := ih (fun v hv => all v (by simp [hv]))
        simp [demand] at tail ⊢
        simp [h, tail]
    change (if b ≤ i then 1 else 0) + demand i (l ++ r) ≤ _
    simp only [depth, price, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at old ⊢
    by_cases lt : i < s
    · rw [zero lt, ite_eq_right (by omega)]
      omega
    split at old <;> split at old <;> split <;> omega
  obtain ⟨jobs,unused,hj,hx',ok⟩ := pack_suffixes e t (us ++ vs) (b :: (l ++ r)) smaller
  obtain ⟨⟨u,ys⟩,hu,he⟩ := List.mem_map.mp (hj.mem_iff.mpr List.mem_cons_self)
  change u = b at he
  subst u
  obtain ⟨js,ks,rfl⟩ := List.append_of_mem hu
  have move : (js ++ (b,ys) :: ks).Perm ((b,ys) :: (js ++ ks)) := List.perm_middle
  refine ⟨(s,a :: ys) :: (js ++ ks), unused, ?_, ?_, ?_⟩
  · have tail := ((move.map Prod.fst).symm.trans hj).cons_inv
    exact (tail.cons s).trans p.symm
  · have perm := (((move.map Prod.snd).flatten.append_right unused).symm.trans hx')
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at perm ⊢
    exact (perm.cons a).trans List.perm_middle.symm
  · intro j h
    rcases List.mem_cons.mp h with rfl | mem
    · intro i lo hi
      change s ≤ i at lo
      by_cases le : i ≤ a.1+t
      · exact ⟨a,List.mem_cons_self,le,by omega⟩
      obtain ⟨z,hz,hit⟩ := ok (b,ys) (move.mem_iff.mpr List.mem_cons_self) i
        (show b ≤ i by omega) hi
      exact ⟨z,List.mem_cons_of_mem _ hz,hit⟩
    exact ok j (move.mem_iff.mpr (List.mem_cons_of_mem _ mem))
termination_by xs.length
decreasing_by rw [hxs]; simp only [List.length_append, List.length_cons]; omega

/-- The depth certificate yields d occurrence-disjoint full menus. -/
theorem pack_menus (xs : List Point) (e t : Int) (d : Nat)
    (multi : ∀ i, 0 ≤ i → i ≤ e+t → d ≤ depth e t i xs) :
    ∃ (menus : List (List Point)) (unused : List Point),
      menus.length = d ∧ (menus.flatten ++ unused).Perm xs ∧
      ∀ ys ∈ menus, Covers e t ys := by
  have cnt (i : Int) (n : Nat) :
      demand i (List.replicate n 0) = if 0 ≤ i then n else 0 := by
    induction n with
    | zero => simp [demand]
    | succ n ih =>
      rw [List.replicate_succ]
      change (if 0 ≤ i then 1 else 0) + demand i (List.replicate n 0) = _
      rw [ih]
      split <;> omega
  obtain ⟨jobs,unused,p,perm,ok⟩ := pack_suffixes e t xs (List.replicate d 0)
    (by intro i hi; rw [cnt]; split; exact multi i (by omega) hi; omega)
  refine ⟨jobs.map Prod.snd,unused,by simpa using p.length_eq,perm,?_⟩
  intro ys h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have hz := (List.mem_replicate.mp (p.mem_iff.mp (List.mem_map_of_mem hj))).2
  have cov := ok j hj
  rw [hz] at cov
  exact cov

end Pebbling.Layer.Stable
