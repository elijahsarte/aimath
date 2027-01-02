module

public import BlochFresh.BranchBarriers
public import BlochFresh.AffineGeometry

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Squared Euclidean distance in coordinates. -/
def distanceSq (a b : ℂ) : ℝ := (a.re-b.re)^2+(a.im-b.im)^2

theorem distanceSq_eq (a b : ℂ) : distanceSq a b = (dist a b)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [distanceSq, Complex.sub_re, Complex.sub_im]
  ring

/-- Weighted squared distances to vertices are bounded by the circumradius
    squared minus the distance squared to the circumcenter. -/
theorem triangle_variance (a b c o : ℂ) (u v : ℝ) :
    let p := a + (u : ℂ)*(b-a) + (v : ℂ)*(c-a)
    (1-u-v)*distanceSq p a + u*distanceSq p b + v*distanceSq p c =
      (1-u-v)*distanceSq o a + u*distanceSq o b + v*distanceSq o c - distanceSq p o := by
  dsimp only [distanceSq]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Every point in a filled triangle lies within the circumradius of at least
    one vertex. The proof works also for obtuse and degenerate triangles. -/
theorem triangle_near_vertex (a b c o : ℂ) (u v R : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ 1) (hR : 0 ≤ R)
    (ha : dist o a ≤ R) (hb : dist o b ≤ R) (hc : dist o c ≤ R) :
    let p := a + (u : ℂ)*(b-a) + (v : ℂ)*(c-a)
    dist p a ≤ R ∨ dist p b ≤ R ∨ dist p c ≤ R := by
  dsimp only
  let p := a + (u : ℂ)*(b-a) + (v : ℂ)*(c-a)
  change dist p a ≤ R ∨ dist p b ≤ R ∨ dist p c ≤ R
  by_contra! h
  obtain ⟨hpa,hpb,hpc⟩ := h
  have hA : distanceSq o a ≤ R^2 := by
    rw [distanceSq_eq]
    have h := mul_nonneg (sub_nonneg.mpr ha) (add_nonneg hR (show 0 ≤ dist o a from dist_nonneg))
    linarith [show (R-dist o a)*(R+dist o a) = R^2-(dist o a)^2 by ring]
  have hB : distanceSq o b ≤ R^2 := by
    rw [distanceSq_eq]
    have h := mul_nonneg (sub_nonneg.mpr hb) (add_nonneg hR (show 0 ≤ dist o b from dist_nonneg))
    linarith [show (R-dist o b)*(R+dist o b) = R^2-(dist o b)^2 by ring]
  have hC : distanceSq o c ≤ R^2 := by
    rw [distanceSq_eq]
    have h := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hR (show 0 ≤ dist o c from dist_nonneg))
    linarith [show (R-dist o c)*(R+dist o c) = R^2-(dist o c)^2 by ring]
  have hpa' : R^2 < distanceSq p a := by
    rw [distanceSq_eq]
    have h := mul_pos (sub_pos.mpr hpa) (show 0 < dist p a+R by linarith)
    linarith [show (dist p a-R)*(dist p a+R) = (dist p a)^2-R^2 by ring]
  have hpb' : R^2 < distanceSq p b := by
    rw [distanceSq_eq]
    have h := mul_pos (sub_pos.mpr hpb) (show 0 < dist p b+R by linarith)
    linarith [show (dist p b-R)*(dist p b+R) = (dist p b)^2-R^2 by ring]
  have hpc' : R^2 < distanceSq p c := by
    rw [distanceSq_eq]
    have h := mul_pos (sub_pos.mpr hpc) (show 0 < dist p c+R by linarith)
    linarith [show (dist p c-R)*(dist p c+R) = (dist p c)^2-R^2 by ring]
  have hW : 0 ≤ 1-u-v := by linarith
  have h1 := mul_le_mul_of_nonneg_left hA hW
  have h2 := mul_le_mul_of_nonneg_left hB hu
  have h3 := mul_le_mul_of_nonneg_left hC hv
  have h4 := mul_le_mul_of_nonneg_left hpa'.le hW
  have h5 := mul_le_mul_of_nonneg_left hpb'.le hu
  have h6 := mul_le_mul_of_nonneg_left hpc'.le hv
  have hpos : 0 ≤ distanceSq p o := by unfold distanceSq; positivity
  have hvar : (1-u-v)*distanceSq p a + u*distanceSq p b + v*distanceSq p c =
      (1-u-v)*distanceSq o a + u*distanceSq o b + v*distanceSq o c - distanceSq p o :=
    triangle_variance a b c o u v
  by_cases hw : 0 < 1-u-v
  · have h7 := mul_lt_mul_of_pos_left hpa' hw
    linarith
  · by_cases hu' : 0 < u
    · have h7 := mul_lt_mul_of_pos_left hpb' hu'
      linarith
    · have hv' : 0 < v := by linarith
      have h7 := mul_lt_mul_of_pos_left hpc' hv'
      linarith

/-- Turn a triangulation with ramified vertices into a global cap, with no
    assumption on the location of an inverse disk's center. -/
theorem triangle_barrier_witness {f : ℂ → ℂ} {R : ℝ} (hf : Normalized f) (hR : 0 ≤ R)
    (cover : ∀ p : ℂ, ∃ (a b c o : ℂ) (u v : ℝ),
      0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧
      p = a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a) ∧
      BranchBarrier f a ∧ BranchBarrier f b ∧ BranchBarrier f c ∧
      dist o a ≤ R ∧ dist o b ≤ R ∧ dist o c ≤ R) : UpperWitness R := by
  apply barrier_net_witness hf
  intro p
  obtain ⟨a,b,c,o,u,v,hu,hv,hs,hp,ha,hb,hc,hda,hdb,hdc⟩ := cover p
  have hnear := triangle_near_vertex a b c o u v R hu hv hs hR hda hdb hdc
  change dist (a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a)) a ≤ R ∨
    dist (a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a)) b ≤ R ∨
    dist (a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a)) c ≤ R at hnear
  rw [← hp] at hnear
  rcases hnear with h | h | h
  · exact ⟨a,ha,by rwa [dist_comm]⟩
  · exact ⟨b,hb,by rwa [dist_comm]⟩
  · exact ⟨c,hc,by rwa [dist_comm]⟩

/-- Any noncollinear pair of generators spans the plane over the reals. -/
theorem lattice_coordinates (a b p : ℂ) (hd : a.re*b.im-a.im*b.re ≠ 0) :
    ∃ x y : ℝ, p = (x : ℂ)*a+(y : ℂ)*b := by
  let D := a.re*b.im-a.im*b.re
  let x := (p.re*b.im-p.im*b.re)/D
  let y := (a.re*p.im-a.im*p.re)/D
  refine ⟨x,y,?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change p.re = (p.re*b.im-p.im*b.re)/D*a.re + (a.re*p.im-a.im*p.re)/D*b.re
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff (show D ≠ 0 from hd)).mpr
    dsimp [D]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change p.im = (p.re*b.im-p.im*b.re)/D*a.im + (a.re*p.im-a.im*p.re)/D*b.im
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff (show D ≠ 0 from hd)).mpr
    dsimp [D]
    ring

/-- The whole lattice, not just one cell, gives a covering net. The two
    triangles in each cell are related by central reflection. -/
theorem lattice_barrier_witness {f : ℂ → ℂ} {R : ℝ} (hf : Normalized f) (hR : 0 ≤ R)
    (a b o offset : ℂ) (hd : a.re*b.im-a.im*b.re ≠ 0)
    (h0 : dist o 0 ≤ R) (ha : dist o a ≤ R) (hb : dist o b ≤ R)
    (barrier : ∀ m n : ℤ, BranchBarrier f (offset+(m : ℂ)*a+(n : ℂ)*b)) : UpperWitness R := by
  apply barrier_net_witness hf
  intro p
  obtain ⟨x,y,hxy⟩ := lattice_coordinates a b (p-offset) hd
  let m : ℤ := ⌊x⌋
  let n : ℤ := ⌊y⌋
  let u : ℝ := x-(m : ℝ)
  let v : ℝ := y-(n : ℝ)
  let q : ℂ := offset+(m : ℂ)*a+(n : ℂ)*b
  have hu : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x)
  have hv : 0 ≤ v := sub_nonneg.mpr (Int.floor_le y)
  have hu1 : u ≤ 1 := by
    change x - (⌊x⌋ : ℝ) ≤ 1
    apply sub_le_iff_le_add.mpr
    linarith only [Int.lt_floor_add_one x]
  have hv1 : v ≤ 1 := by
    change y - (⌊y⌋ : ℝ) ≤ 1
    apply sub_le_iff_le_add.mpr
    linarith only [Int.lt_floor_add_one y]
  have hp : p = q+(u : ℂ)*a+(v : ℂ)*b := by
    dsimp [q,u,v]
    push_cast
    linear_combination hxy
  have hq : BranchBarrier f q := barrier m n
  have hqa : BranchBarrier f (q+a) := by
    have he : offset+((m+1 : ℤ) : ℂ)*a+((n : ℤ) : ℂ)*b = q+a := by
      dsimp [q]
      push_cast
      ring
    rw [← he]
    exact barrier (m+1) (n)
  have hqb : BranchBarrier f (q+b) := by
    have he : offset+((m : ℤ) : ℂ)*a+((n+1 : ℤ) : ℂ)*b = q+b := by
      dsimp [q]
      push_cast
      ring
    rw [← he]
    exact barrier (m) (n+1)
  have hqab : BranchBarrier f (q+a+b) := by
    have he : offset+((m+1 : ℤ) : ℂ)*a+((n+1 : ℤ) : ℂ)*b = q+a+b := by
      dsimp [q]
      push_cast
      ring
    rw [← he]
    exact barrier (m+1) (n+1)
  by_cases huv : u+v ≤ 1
  · have hnear := triangle_near_vertex 0 a b o u v R hu hv huv hR h0 ha hb
    change dist (0+(u : ℂ)*(a-0)+(v : ℂ)*(b-0)) 0 ≤ R ∨
      dist (0+(u : ℂ)*(a-0)+(v : ℂ)*(b-0)) a ≤ R ∨
      dist (0+(u : ℂ)*(a-0)+(v : ℂ)*(b-0)) b ≤ R at hnear
    have he : 0+(u : ℂ)*(a-0)+(v : ℂ)*(b-0) = p-q := by rw [hp]; ring
    rw [he] at hnear
    rcases hnear with h | h | h
    · refine ⟨q,hq,?_⟩
      rw [dist_comm q p, dist_eq_norm]
      simpa only [dist_eq_norm, sub_zero] using h
    · refine ⟨q+a,hqa,?_⟩
      rw [dist_comm (q+a) p, dist_eq_norm]
      rw [dist_eq_norm] at h
      have hEq : p-(q+a) = p-q-a := by ring
      rw [hEq]
      exact h
    · refine ⟨q+b,hqb,?_⟩
      rw [dist_comm (q+b) p, dist_eq_norm]
      rw [dist_eq_norm] at h
      have hEq : p-(q+b) = p-q-b := by ring
      rw [hEq]
      exact h
  · have hu' : 0 ≤ 1-u := by linarith
    have hv' : 0 ≤ 1-v := by linarith
    have hs' : (1-u)+(1-v) ≤ 1 := by linarith
    have hnear := triangle_near_vertex 0 a b o (1-u) (1-v) R hu' hv' hs' hR h0 ha hb
    change dist (0+((1-u : ℝ) : ℂ)*(a-0)+((1-v : ℝ) : ℂ)*(b-0)) 0 ≤ R ∨
      dist (0+((1-u : ℝ) : ℂ)*(a-0)+((1-v : ℝ) : ℂ)*(b-0)) a ≤ R ∨
      dist (0+((1-u : ℝ) : ℂ)*(a-0)+((1-v : ℝ) : ℂ)*(b-0)) b ≤ R at hnear
    have he : 0+((1-u : ℝ) : ℂ)*(a-0)+((1-v : ℝ) : ℂ)*(b-0) = q+a+b-p := by
      rw [hp]
      push_cast
      ring
    rw [he] at hnear
    rcases hnear with h | h | h
    · exact ⟨q+a+b,hqab,by simpa only [dist_eq_norm,sub_zero] using h⟩
    · refine ⟨q+b,hqb,?_⟩
      rw [dist_eq_norm] at h ⊢
      have hEq : q+b-p = q+a+b-p-a := by ring
      rw [hEq]
      exact h
    · refine ⟨q+a,hqa,?_⟩
      rw [dist_eq_norm] at h ⊢
      have hEq : q+a-p = q+a+b-p-b := by ring
      rw [hEq]
      exact h

#print axioms lattice_coordinates
#print axioms lattice_barrier_witness
#print axioms distanceSq_eq
#print axioms triangle_variance
#print axioms triangle_near_vertex
#print axioms triangle_barrier_witness
end BlochFresh
