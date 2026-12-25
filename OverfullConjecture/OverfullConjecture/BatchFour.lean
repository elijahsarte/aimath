module

public import OverfullConjecture.BatchThree

@[expose] public section

namespace OverfullConjecture

/-! R40: fourth batch consolidation. Counting/flow identities that still need
combinatorial witnesses are explicit premises. No external theorem is admitted. -/

/-- R33: even-intersection tight subtraction from the exact uncrossing identity. -/
theorem tight_subtraction_counts (k a b p q extra : ℕ)
    (ha : a = k) (hb : b = k) (hp : k ≤ p) (hq : k ≤ q)
    (he : a + b = p + q + 2 * extra) : p = k ∧ q = k ∧ extra = 0 := by omega

/-- R33: two large disjoint representatives and at least three outside vertices. -/
theorem two_block_order_bound (n k s t outside : ℕ)
    (hs : k + 1 + k % 2 ≤ s) (ht : k + 1 + k % 2 ≤ t)
    (ho : 3 ≤ outside) (hn : n = s + t + outside) :
    2 * (k + 1 + k % 2) + 3 ≤ n := by omega

/-- Complement incidence counts: internal missing edges contribute twice. -/
theorem complement_incidence_bound (internal boundary other cap : ℕ)
    (hi : internal ≤ cap) :
    2 * internal + boundary ≤ min (2 * (internal + boundary + other))
      (internal + boundary + other + cap) := by
  exact le_min (by omega) (by omega)

/-- R33: disjoint palette reservation, using three independent bounds. -/
theorem reserved_palette_budget (k L p d x y z : ℕ)
    (hL : x ≤ L) (hp : y ≤ p) (hd : z ≤ d)
    (hk : L + p + d ≤ k) : x + y + z ≤ k := by omega

/-- R34: a minimally imbalanced split is integral, nonnegative, and exact. -/
theorem parity_split_counts (a x y : ℕ) (b : ℤ)
    (hx : 2 * (x : ℤ) = (a : ℤ) + b)
    (hy : 2 * (y : ℤ) = (a : ℤ) - b) :
    x + y = a ∧ (x : ℤ) - (y : ℤ) = b := by omega

/-- R34: two new vertices have equal port totals if the imbalance sums to zero. -/
theorem parity_split_total (D X Y k m : ℕ)
    (hD : X + Y = D) (hbal : X = Y) (hm : 2 * m + D = 2 * k) :
    X + m = k ∧ Y + m = k := by omega

/-- R34: an even shore with a bounded signed flow gives both mixed odd cuts. -/
theorem two_port_mixed_cuts (k cut flow left right : ℤ)
    (hl : left = k + cut - flow) (hr : right = k + cut + flow)
    (hlo : -cut ≤ flow) (hhi : flow ≤ cut) : k ≤ left ∧ k ≤ right := by omega

/-- R34: simple two-vertex completion forces the deficiency and mutual-edge budget. -/
theorem simple_two_port_necessary (k D m : ℕ)
    (hm : m ≤ 1) (hD : D + 2 * m = 2 * k) :
    2 * k - 2 ≤ D ∧ D ≤ 2 * k := by omega

/-- R34: conversely the even deficiency interval determines a simple mutual edge. -/
theorem simple_two_port_budget (k D : ℕ) (hpar : D % 2 = 0)
    (hlo : 2 * k - 2 ≤ D) (hhi : D ≤ 2 * k) :
    ∃ m : ℕ, m ≤ 1 ∧ D + 2 * m = 2 * k := by
  exact ⟨k - D / 2, by omega, by omega⟩

/-- R35: directed crossing counts give the cut condition of a prescribed orientation. -/
theorem orientation_cut_necessity (outgoing incoming cut flow : ℤ)
    (ho : 0 ≤ outgoing) (hi : 0 ≤ incoming)
    (hc : cut = outgoing + incoming) (hf : flow = outgoing - incoming) :
    -cut ≤ flow ∧ flow ≤ cut := by omega

/-- R35: balanced component with at most four odd vertices: parity and
nonzero cut already suffice for a split with at most two plus/minus signs. -/
theorem four_odd_component_cut (cut flow : ℤ)
    (hc : 0 ≤ cut) (hl : -2 ≤ flow) (hh : flow ≤ 2)
    (hp : cut % 2 = flow % 2) (hz : cut = 0 → flow = 0) :
    -cut ≤ flow ∧ flow ≤ cut := by omega

/-- R35: the extremal imbalance of a balanced sign assignment on a shore. -/
theorem balanced_sign_shore_bound (p q p' q' : ℕ)
    (hb : p + p' = q + q') :
    (p : ℤ) - q ≤ min (p + q : ℤ) (p' + q' : ℤ) ∧
    -(min (p + q : ℤ) (p' + q' : ℤ)) ≤ (p : ℤ) - q := by omega

/-- R36: exact expanded even-set row under pair identification. -/
theorem pair_compression_row (k a m eps q : ℕ)
    (ha : a % 2 = 0) (hpos : 2 ≤ a) (hm : m = q + eps) :
    q ≤ k * ((a - 1) / 2) ↔
      2 * m + 2 * k ≤ k * a + 2 * eps := by
  have he : a = 2 * ((a - 1) / 2) + 2 := by omega
  have h := congrArg (fun z : ℕ => k * z) he
  rw [Nat.mul_add] at h
  have h1 : k * (2 * ((a - 1) / 2)) = 2 * (k * ((a - 1) / 2)) := by ring
  have h2 : k * 2 = 2 * k := by ring
  rw [h1, h2] at h
  omega

/-- R36: removing a vertex pair from an odd graph gives its exterior slack. -/
theorem pair_exterior_slack (k h m L s t : ℕ)
    (hm : m + t = k * (h + 1)) (hs : m = s + L) :
    L + t ≥ k → s ≤ k * h := by
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

/-- R36: equality in the deletion bound gives a tight exterior. -/
theorem tight_exterior_row (k h m L s t : ℕ)
    (hm : m + t = k * (h + 1)) (hs : m = s + L)
    (he : L + t = k) : s = k * h := by
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

/-- R36: disjoint deficient endpoint pairs cannot both obey the even-critical
endpoint bound when they exhaust the total deficiency. -/
theorem even_critical_disjoint_pairs (D a b : ℕ)
    (hD : D = a + b) (ha : 2 * (a + 1) ≤ D) (hb : 2 * (b + 1) ≤ D) : False := by omega

/-- R37: an odd critical support needs positive deficiency outside the endpoints. -/
theorem odd_critical_outside_deficiency (k t D a b : ℕ)
    (hD : D = k + 2 * t) (hpair : a + b + 2 ≤ k) :
    2 * (t + 1) ≤ D - (a + b) := by omega

/-- R37: with exactly three deficient vertices, each has the sharper bound
when the other two missing sets fit the parity budget. -/
theorem three_deficient_lower_bound (k t a b c : ℕ)
    (hD : a + b + c = k + 2 * t) (hpair : a + b ≤ k + t - 1)
    (hk : 1 ≤ k) : t + 1 ≤ c := by omega

/-- R37: each color missing at an odd number of vertices has an integer excess. -/
theorem odd_missing_excess (m : ℕ) (hm : m % 2 = 1) :
    ∃ s : ℕ, m = 1 + 2 * s := ⟨m / 2, by omega⟩

/-- R37: if the total excess is one, any repeated color has exactly three holes. -/
theorem one_slack_repeated_color (m : ℕ) (hm : m % 2 = 1)
    (hr : 1 < m) (hb : (m - 1) / 2 ≤ 1) : m = 3 := by omega

/-- R38: counting matched endpoints on an odd shore. -/
theorem exposed_matching_cut_identity (h a c e X : ℕ)
    (hcount : 2 * a + c + e = 2 * h + 1) (hdef : a + X = h) :
    2 * X + 1 = c + e := by omega

/-- R38: exposure probability has a positive branch whenever the deficiency is positive.
The marginal equality uses integer weights with a common denominator. -/
theorem exposed_positive_mass (k W a mass : ℕ)
    (hW : 0 < W) (ha : 0 < a) (hm : k * mass = W * a) : 0 < mass := by
  by_contra hn
  have hz : mass = 0 := by omega
  rw [hz, Nat.mul_zero] at hm
  have hp := Nat.mul_pos hW ha
  omega

/-- R38: a conditional row violation consumes at least one unit above its slack. -/
theorem conditional_row_threshold (L t X : ℕ) (hL : L ≤ t) (hx : t < X) :
    t + 1 - L ≤ X - L ∧ 0 < t + 1 - L := by omega

/-- R38: the conditional Markov numerator follows from the lower-bound budget.
All masses use a common denominator; the row sum and violation cost are explicit. -/
theorem conditional_row_mass (total base excess bad cost : ℕ)
    (hbudget : base + excess ≤ total) (hbad : bad * cost ≤ excess) :
    bad * cost ≤ total - base := by omega

/-- R38: finite union-bound safety, using a common exact scale B for all rows. -/
theorem conditional_union_good {r q : ℕ} (w : Fin r → ℕ)
    (P : Fin r → Fin q → ℕ) (B : ℕ) (Good : Fin r → Prop)
    (hbad : ∀ j, 0 < w j → ¬ Good j → ∃ s, B ≤ P j s)
    (hmean : (∑ j, w j * (∑ s, P j s)) < (∑ j, w j) * B) :
    ∃ j, 0 < w j ∧ Good j := by
  obtain ⟨j, hw, hp⟩ := weighted_average_witness w (fun j => ∑ s, P j s) B hmean
  refine ⟨j, hw, ?_⟩
  by_contra hn
  obtain ⟨s, hs⟩ := hbad j hw hn
  have hle : P j s ≤ ∑ i, P j i := Finset.single_le_sum (fun i _ => Nat.zero_le (P j i)) (Finset.mem_univ s)
  omega

/-- R39: residual deficiency after removing two prescribed exposures. -/
theorem paired_deficiency (k d a b r : ℕ)
    (hk : 2 ≤ k) (hb : b ≤ 2) (ha : d + a = k)
    (hba : b ≤ a) (hr : r + (2 - b) = d) : r + (a - b) = k - 2 := by omega

/-- R39: the joint deficit identity is equivalent to the residual row bound. -/
theorem paired_slack_row (l h m t a b X Y : ℕ)
    (hm : m + t = (l + 2) * h) (ha : a + X = h) (hb : b + Y = h) :
    m ≤ l * h + a + b ↔ X + Y ≤ t := by
  rw [Nat.add_mul] at hm
  have h2 : 2 * h = h + h := by omega
  rw [h2] at hm
  omega

/-- R39: a joint-safe row is safe after either single removal. -/
theorem paired_row_individual (t X Y : ℕ) (h : X + Y ≤ t) : X ≤ t ∧ Y ≤ t := by omega

/-- R39: endpoint counting on an odd shore for the union of two matchings. -/
theorem paired_cut_identity (h a b c B X Y : ℕ)
    (ha : a + X = h) (hb : b + Y = h)
    (hcount : 2 * (a + b) + c + B = 2 * (2 * h + 1)) :
    2 * (X + Y) + 2 = c + B := by omega

/-- R39: parity-rounded cut capacity gives a sufficient joint safety bound. -/
theorem paired_cut_sufficient (X Y c B C t : ℕ)
    (he : 2 * (X + Y) + 2 = c + B) (hc : c ≤ C)
    (ht : C + B ≤ 2 * t + 2) : X + Y ≤ t := by omega

/-- R39: removal of two sets equals removal of their union, at the edge level. -/
theorem paired_removal_edges {n : ℕ} (G : Graph n) (M N : Finset (Edge n)) :
    (removeEdges (removeEdges G M) N).edges = (removeEdges G (M ∪ N)).edges := by
  ext e
  simp only [removeEdges, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- R39: internal edges of a disjoint second matching are unaffected by first removal. -/
theorem paired_inside_second {n : ℕ} (G : Graph n) (M N : Finset (Edge n))
    (hd : Disjoint M N) (S : Finset (Fin n)) :
    inside (removeEdges G M) S ∩ N = inside G S ∩ N := by
  rw [inside_removeEdges]
  ext e
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · intro h
    refine ⟨⟨h.1, ?_⟩, h.2⟩
    intro hm
    exact (Finset.disjoint_left.mp hd) hm h.2

/-- R39: exact graph-level joint density test for actual disjoint matchings.
All vertex sets are checked; no odd-only reduction or existence is assumed. -/
theorem paired_graph_slack_iff {n l : ℕ} (G : Graph n) (M N : Finset (Edge n))
    (hm : EdgeMatching M) (hn : EdgeMatching N) (hd : Disjoint M N)
    (hno : ¬ HasOverfull G (l + 2)) :
    (¬ HasOverfull (removeEdges (removeEdges G M) N) l) ↔
    ∀ S : Finset (Fin n),
      (S.card / 2 - (inside G S ∩ M).card) +
      (S.card / 2 - (inside G S ∩ N).card) ≤
      (l + 2) * (S.card / 2) - (inside G S).card := by
  rw [removal_no_overfull_iff]
  have hrow (S : Finset (Fin n)) :
      (inside (removeEdges G M) S).card ≤ l * (S.card / 2) +
          (inside (removeEdges G M) S ∩ N).card ↔
      (S.card / 2 - (inside G S ∩ M).card) +
          (S.card / 2 - (inside G S ∩ N).card) ≤
          (l + 2) * (S.card / 2) - (inside G S).card := by
    have hcount := inside_removal_count G M S
    have hM := matching_inside_capacity G M hm S
    have hN := matching_inside_capacity G N hn S
    have hG : (inside G S).card ≤ (l + 2) * (S.card / 2) := by
      by_contra h
      exact hno ⟨S, Nat.lt_of_not_ge h⟩
    rw [paired_inside_second G M N hd S]
    rw [Nat.add_mul] at hG ⊢
    have ht : 2 * (S.card / 2) = S.card / 2 + S.card / 2 := by omega
    rw [ht] at hG ⊢
    omega
  exact ⟨fun h S => (hrow S).mp (h S), fun h S => (hrow S).mpr (h S)⟩

/-- R39: the graph-level lifting theorem uses two genuinely fresh colors. -/
theorem paired_graph_coloring {n l : ℕ} (G : Graph n) (M N : Finset (Edge n))
    (hm : EdgeMatching M) (hn : EdgeMatching N)
    (hc : Colorable (removeEdges (removeEdges G M) N) l) : Colorable G (l + 2) := by
  exact matching_color_extension G M hm (matching_color_extension (removeEdges G M) N hn hc)

/-- R39: joint safety implies safety of each original matching on its own. -/
theorem paired_graph_individual {n l : ℕ} (G : Graph n) (M N : Finset (Edge n))
    (hm : EdgeMatching M) (hn : EdgeMatching N) (hd : Disjoint M N)
    (hno : ¬ HasOverfull G (l + 2))
    (hjoint : ¬ HasOverfull (removeEdges (removeEdges G M) N) l) :
    (¬ HasOverfull (removeEdges G M) (l + 1)) ∧
    (¬ HasOverfull (removeEdges G N) (l + 1)) := by
  have h := (paired_graph_slack_iff G M N hm hn hd hno).mp hjoint
  have hno' : ¬ HasOverfull G ((l + 1) + 1) := hno
  constructor
  · apply (actual_matching_slack_iff G M hm hno').mpr
    intro S
    have hs := h S
    change S.card / 2 - (inside G S ∩ M).card ≤ (l + 2) * (S.card / 2) - (inside G S).card
    omega
  · apply (actual_matching_slack_iff G N hn hno').mpr
    intro S
    have hs := h S
    change S.card / 2 - (inside G S ∩ N).card ≤ (l + 2) * (S.card / 2) - (inside G S).card
    omega

/-- Degree accounting for the actual edge deletion, with no matching premise. -/
theorem degree_removal_count {n : ℕ} (G : Graph n) (M : Finset (Edge n)) (v : Fin n) :
    degree (removeEdges G M) v +
      ((G.edges.filter (fun e => e.1 = v ∨ e.2 = v)) ∩ M).card = degree G v := by
  classical
  let A := G.edges.filter (fun e => e.1 = v ∨ e.2 = v)
  have he : (removeEdges G M).edges.filter (fun e => e.1 = v ∨ e.2 = v) = A \ M := by
    ext e
    simp only [removeEdges, A, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hs : A ∩ M ⊆ A := fun _ h => (Finset.mem_inter.mp h).1
  have hi : A \ (A ∩ M) = A \ M := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h := Finset.card_sdiff_add_card_eq_card hs
  rw [hi, ← he] at h
  exact h

/-- The paired degree loss identity on actual graphs with disjoint removals. -/
theorem paired_degree_removal_count {n : ℕ} (G : Graph n) (M N : Finset (Edge n))
    (hd : Disjoint M N) (v : Fin n) :
    degree (removeEdges (removeEdges G M) N) v +
      ((G.edges.filter (fun e => e.1 = v ∨ e.2 = v)) ∩ M).card +
      ((G.edges.filter (fun e => e.1 = v ∨ e.2 = v)) ∩ N).card = degree G v := by
  have h1 := degree_removal_count G M v
  have h2 := degree_removal_count (removeEdges G M) N v
  have he : (removeEdges G M).edges.filter (fun e => e.1 = v ∨ e.2 = v) ∩ N =
      G.edges.filter (fun e => e.1 = v ∨ e.2 = v) ∩ N := by
    ext e
    simp only [removeEdges, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · intro h
      exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩
    · intro h
      refine ⟨⟨⟨h.1.1, ?_⟩, h.1.2⟩, h.2⟩
      intro hm
      exact (Finset.disjoint_left.mp hd) hm h.2
  rw [he] at h2
  omega

/-- R38: a positive exposure mass in an actual finite ensemble has a witness. -/
theorem exposure_ensemble_witness {r : ℕ} (w : Fin r → ℕ) (exposed : Fin r → Prop)
    [DecidablePred exposed] (k a : ℕ)
    (hW : 0 < (∑ i, w i)) (ha : 0 < a)
    (hm : k * (∑ i, if exposed i then w i else 0) = (∑ i, w i) * a) :
    ∃ i, 0 < w i ∧ exposed i := by
  have hp := exposed_positive_mass k (∑ i, w i) a
    (∑ i, if exposed i then w i else 0) hW ha hm
  by_contra hn
  have hz : (∑ i, if exposed i then w i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : exposed i
    · have hw : w i = 0 := by
        by_contra hw
        exact hn ⟨i, Nat.pos_of_ne_zero hw, h⟩
      simp [h, hw]
    · simp [h]
  omega

/-- R37: the total excess of an odd exterior is fixed by its edge count.
The color counts and their partition identity are the explicit inputs. -/
theorem exterior_missing_budget {k : ℕ} (h s m : ℕ) (a X : Fin k → ℕ)
    (hcap : ∀ i, a i + X i = h) (he : (∑ i, a i) = m)
    (hs : m + s = k * h) : (∑ i, X i) = s := by
  have hsum : (∑ i, a i) + (∑ i, X i) = k * h := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i, (a i + X i)) = ∑ _i : Fin k, h := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcap i
      _ = k * h := by simp
  omega

end OverfullConjecture
