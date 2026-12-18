import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Counts of the 15 nonempty masks on four exits, zero padding allowed.
A split covers every nonsingleton row and uses two disjoint doubled columns. -/
namespace Pebbling.IncidenceSplit

def Good (a b shared outside : ℕ) : Prop :=
  a=2 ∧ b=2 ∧ shared=0 ∧ outside=0

theorem split (a b c d ab ac ad bc bd cd abc abd acd bcd abcd : ℕ)
    (A B C D : ℕ)
    (ha : A=a+ab+ac+ad+abc+abd+acd+abcd)
    (hb : B=b+ab+bc+bd+abc+abd+bcd+abcd)
    (hc : C=c+ac+bc+cd+abc+acd+bcd+abcd)
    (hd : D=d+ad+bd+cd+abd+acd+bcd+abcd)
    (six : a+b+c+d+ab+ac+ad+bc+bd+cd+abc+abd+acd+bcd+abcd=6)
    (wa : A≤2) (wb : B≤2) (wc : C≤2) (wd : D≤2) :
    Good A B (ab+abc+abd+abcd) cd ∨
    Good A C (ac+abc+acd+abcd) bd ∨
    Good A D (ad+abd+acd+abcd) bc ∨
    Good B C (bc+abc+bcd+abcd) ad ∨
    Good B D (bd+abd+bcd+abcd) ac ∨
    Good C D (cd+acd+bcd+abcd) ab := by
  unfold Good
  have total : A+B+C+D=6+(ab+ac+ad+bc+bd+cd)+2*(abc+abd+acd+bcd)+3*abcd := by
    rw [ha,hb,hc,hd,← six,show 2*(abc+abd+acd+bcd)=(abc+abd+acd+bcd)+(abc+abd+acd+bcd) by omega,
      show 3*abcd=abcd+abcd+abcd by omega]
    ac_rfl
  clear ha hb hc hd six
  have surplus : ab+ac+ad+bc+bd+cd+2*(abc+abd+acd+bcd)+3*abcd≤2 := by omega
  have triple : abc=1 ∨ abd=1 ∨ acd=1 ∨ bcd=1 ∨
      (abc=0 ∧ abd=0 ∧ acd=0 ∧ bcd=0 ∧ abcd=0) := by omega
  rcases triple with h|h|h|h|h
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · have pair : (ab=0 ∧ cd=0) ∨ (ac=0 ∧ bd=0) ∨ (ad=0 ∧ bc=0) := by omega
    by_cases low : A+B+C+D≤6
    · have zero : ab+ac+ad+bc+bd+cd=0 := by omega
      have cases : (A=2 ∧ B=2) ∨ (A=2 ∧ C=2) ∨ (A=2 ∧ D=2) ∨
          (B=2 ∧ C=2) ∨ (B=2 ∧ D=2) ∨ (C=2 ∧ D=2) := by omega
      rcases cases with h'|h'|h'|h'|h'|h'
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))
    rcases pair with q|q|q
    · by_cases both : A=2 ∧ B=2
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    · by_cases both : A=2 ∧ C=2
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · by_cases both : A=2 ∧ D=2
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))

#print axioms split
end Pebbling.IncidenceSplit
