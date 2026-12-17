import Std

/- OpenAI Codex. Exact maximum rounded half-mass at fixed tree output. -/
namespace ForestCapacity

inductive Forest where
  | leaf
  | pair (a b : Forest)
  | stem (children : Forest)

open Forest

def Stock : Forest → Type
  | leaf => Nat
  | pair a b => Stock a × Stock b
  | stem a => Nat × Stock a

private def half (x : Nat) := x/2
private def rounded (x : Nat) := (x+1)/2

def output : (t : Forest) → Stock t → Nat
  | leaf, x => half x
  | pair a b, x => output a x.1 + output b x.2
  | stem a, x => (x.1 + output a x.2)/2

def weight : (t : Forest) → Stock t → Nat
  | leaf, x => rounded x
  | pair a b, x => weight a x.1 + weight b x.2
  | stem a, x => (x.1+1)/2 + weight a x.2

def slope : Forest → Nat
  | leaf => 1
  | pair a b => max (slope a) (slope b)
  | stem a => 2*slope a

def bias : Forest → Nat
  | leaf => 1
  | pair a b => bias a + bias b
  | stem a => bias a + slope a

theorem positive (t : Forest) : 1 ≤ slope t := by
  induction t <;> simp only [slope] <;> omega

theorem upper (t : Forest) (x : Stock t) :
    weight t x ≤ bias t + slope t * output t x := by
  induction t with
  | leaf => simp only [weight,bias,slope,output,half,rounded]; omega
  | pair a b ia ib =>
    simp only [weight,bias,slope,output,Nat.mul_add]
    have := ia x.1
    have := ib x.2
    have := Nat.mul_le_mul_right (output a x.1) (Nat.le_max_left (slope a) (slope b))
    have := Nat.mul_le_mul_right (output b x.2) (Nat.le_max_right (slope a) (slope b))
    omega
  | stem a ih =>
    simp only [weight,bias,slope,output]
    have h := ih x.2
    have hz := Nat.mul_le_mul_left (slope a)
      (show (x.1+1)/2 + output a x.2 ≤ 1 + 2*((x.1+output a x.2)/2) by omega)
    have hp := Nat.mul_le_mul_right ((x.1+1)/2) (positive a)
    simp only [Nat.mul_add,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc] at hz hp
    rw [Nat.mul_comm (slope a) 2] at hz
    omega

theorem attainable (t : Forest) (y : Nat) :
    ∃ x : Stock t, output t x = y ∧ weight t x = bias t + slope t*y := by
  induction t generalizing y with
  | leaf =>
    refine ⟨2*y+1,?_⟩
    simp only [weight,output,bias,slope,half,rounded]
    omega
  | pair a b ia ib =>
    by_cases h : slope a ≤ slope b
    · obtain ⟨x,hx,wx⟩ := ia 0
      obtain ⟨z,hz,wz⟩ := ib y
      exact ⟨(x,z),by simp [weight,output,bias,slope, hx,hz,wx,wz,Nat.max_eq_right h,Nat.add_assoc]⟩
    · obtain ⟨x,hx,wx⟩ := ia y
      obtain ⟨z,hz,wz⟩ := ib 0
      refine ⟨(x,z),?_⟩
      simp [weight,output,bias,slope,hx,hz,wx,wz,Nat.max_eq_left (Nat.le_of_not_ge h)]
      omega
  | stem a ih =>
    obtain ⟨x,hx,wx⟩ := ih (2*y+1)
    refine ⟨(0,x),?_⟩
    simp [weight,output,bias,slope,hx,wx,Nat.mul_add,← Nat.mul_assoc]
    rw [Nat.mul_comm (slope a) 2]
    omega

#print axioms upper
#print axioms attainable
end ForestCapacity
