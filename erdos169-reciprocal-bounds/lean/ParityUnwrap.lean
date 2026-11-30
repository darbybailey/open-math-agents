import Mathlib.Tactic

namespace Erdos169Digits

/-- A low parity restriction on representatives in the interval from zero to L. -/
def Admissible (B L x : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ L ∧ (L - (B + 1) / 2 < x ∨ x % 2 = 0)

private theorem increment {B d x y : ℤ}
    (_b : 0 < B) (step0 : 0 ≤ d) (step1 : d < B)
    (lo : 0 ≤ x) (hi : x < B) (next : y = (x + d) % B) :
    y - x = d ∨ y - x = d - B := by
  by_cases small : x + d < B
  · left
    rw [next, Int.emod_eq_of_lt (by omega) small]
    omega
  · right
    have fix : (x + d) % B = (x + d - B) % B := by simp
    rw [next, fix, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Five consecutive residues from this digit alphabet lift to an ordinary arithmetic progression. -/
theorem unwrap_five {B L d x₀ x₁ x₂ x₃ x₄ : ℤ}
    (b : 0 < B) (odd : B % 2 = 1) (span : 3 * L < 2 * B)
    (step0 : 0 ≤ d) (step1 : d < B)
    (a₀ : Admissible B L x₀) (a₁ : Admissible B L x₁)
    (a₂ : Admissible B L x₂) (a₃ : Admissible B L x₃)
    (a₄ : Admissible B L x₄)
    (n₁ : x₁ = (x₀+d)%B) (n₂ : x₂ = (x₁+d)%B)
    (n₃ : x₃ = (x₂+d)%B) (n₄ : x₄ = (x₃+d)%B) :
    ∃ e : ℤ, x₁-x₀=e ∧ x₂-x₁=e ∧ x₃-x₂=e ∧ x₄-x₃=e := by
  rcases a₀ with ⟨l₀,h₀,p₀⟩
  rcases a₁ with ⟨l₁,h₁,p₁⟩
  rcases a₂ with ⟨l₂,h₂,p₂⟩
  rcases a₃ with ⟨l₃,h₃,p₃⟩
  rcases a₄ with ⟨l₄,h₄,p₄⟩
  have e₁ := increment b step0 step1 l₀ (by omega) n₁
  have e₂ := increment b step0 step1 l₁ (by omega) n₂
  have e₃ := increment b step0 step1 l₂ (by omega) n₃
  have e₄ := increment b step0 step1 l₃ (by omega) n₄
  clear n₁ n₂ n₃ n₄
  use x₁ - x₀
  rcases e₁ with e₁|e₁ <;> rcases e₂ with e₂|e₂ <;>
    rcases e₃ with e₃|e₃ <;> rcases e₄ with e₄|e₄ <;> omega

#print axioms unwrap_five
end Erdos169Digits
