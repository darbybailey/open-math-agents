import Mathlib.Tactic.IntervalCases

namespace GreedyFive

/-- All finite base-five words whose digits belong to 0,1,2,3. -/
inductive Word : ℕ → Prop
  | zero : Word 0
  | push {q r : ℕ} : Word q → r < 4 → Word (5*q+r)

theorem split {x : ℕ} (h : Word x) : Word (x/5) ∧ x%5 < 4 := by
  cases h with
  | zero => exact ⟨Word.zero, by decide⟩
  | @push q r w hr =>
    have e : (5*q+r)/5 = q := by omega
    exact ⟨e.symm ▸ w, by omega⟩

theorem residues : ∀ a d : Fin 5,
    (∀ i : Fin 5, (a.val+i.val*d.val)%5 < 4) → d.val = 0 := by decide

theorem free (a d : ℕ) (h : ∀ i < 5, Word (a+i*d)) : d=0 := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases hz : d=0
    · exact hz
    have hd := residues ⟨a%5, by omega⟩ ⟨d%5, by omega⟩ (by
      intro i
      have hr := (split (h i.val i.isLt)).2
      change (a%5+i.val*(d%5))%5<4
      simpa [Nat.add_mod,Nat.mul_mod] using hr)
    change d%5=0 at hd
    have hd' := ih (d/5) (by omega) (a/5) (by
      intro i hi
      have ht := (split (h i hi)).1
      have eq : a/5+i*(d/5)=(a+i*d)/5 := by interval_cases i <;> omega
      rw [eq]; exact ht)
    omega

/-- No positive common difference in the shifted set of positive integers. -/
theorem shifted_free (a d : ℕ) (h : ∀ i < 5, ∃ x, Word x ∧ a+i*d=x+1) : d=0 := by
  obtain ⟨v,_,hv⟩ := h 0 (by decide)
  simp at hv
  apply free v d
  intro i hi
  obtain ⟨x,hx,eq⟩ := h i hi
  have : v+i*d=x := by omega
  exact this.symm ▸ hx

#print axioms shifted_free
end GreedyFive
