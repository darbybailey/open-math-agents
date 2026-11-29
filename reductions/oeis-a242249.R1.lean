import OMAStatements.S_oeis_a242249

/-! Two finite-palette bounds for the growth conjecture of A242249.
Color-distinct sibling slots give a lower plane-tree count. Allowing a
list of children in each color slot gives an upper plane-tree count. -/
open Filter
open scoped Topology

namespace OMA.R_oeis_a242249_R1

/-- Lower bound from choosing at most one child per color at each vertex. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, OMA.S_oeis_a242249.IsA242249 A →
    ∀ k : ℕ, 2 ≤ k →
      (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) ≤ OMA.S_oeis_a242249.growth A k / k

/-- Upper bound from allowing an ordered list of children for each color. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, OMA.S_oeis_a242249.IsA242249 A →
    ∀ k : ℕ, 2 ≤ k →
      OMA.S_oeis_a242249.growth A k / k ≤ (1 + 1 / (k : ℝ)) ^ (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242249.main := by
  intro hL hU A hA
  have hlim := Real.tendsto_one_add_div_pow_exp (1 : ℝ)
  have hfactor : Tendsto (fun k : ℕ => 1 + 1 / (k : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hupper : Tendsto (fun k : ℕ => (1 + 1 / (k : ℝ)) ^ (k+1)) atTop (𝓝 (Real.exp 1)) := by
    simpa only [pow_succ, mul_one] using hlim.mul hfactor
  have hd : Tendsto (fun k : ℕ => OMA.S_oeis_a242249.growth A k / k) atTop (𝓝 (Real.exp 1)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim.comp (tendsto_sub_atTop_nat 1)) hupper
      ((eventually_ge_atTop 2).mono (fun k hk => hL A hA k hk))
      ((eventually_ge_atTop 2).mono (fun k hk => hU A hA k hk))
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun k : ℕ => OMA.S_oeis_a242249.growth A k / ((k : ℝ) * Real.exp 1)) _ _
  simpa only [div_mul_eq_div_div, div_self (Real.exp_ne_zero 1)] using hd.div_const (Real.exp 1)

end OMA.R_oeis_a242249_R1
