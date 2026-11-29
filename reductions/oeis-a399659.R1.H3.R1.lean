import OMAReductions.R_oeis_a399659_R1

/-!
Related prior work on A399659: Sourabh Kumar Soni's 27 November 2026
formalization uses the meromorphic-order obstruction for polynomial ODEs.
This file develops the finite-pole implication for the board's H3 and leaves
the recurrence-to-ODE and substitution steps as hypotheses.
https://github.com/sourabhsoni0104/4321/blob/a03da5b54d38c905902f63907993c35ea2491119/formal/InvolutionPoles/Obstructions.lean
-/

open Filter Set
open scoped Topology BigOperators

namespace OMA.R_oeis_a399659_R1_H3_R1

/-- Differentiating a genuine pole increases its pole order by exactly one. -/
theorem order_iteratedDeriv_of_pole {f : ℂ → ℂ} {x : ℂ} {m : ℤ}
    (hm : m < 0) (hf : meromorphicOrderAt f x = m) (j : ℕ) :
    meromorphicOrderAt (iteratedDeriv j f) x = ((m - (j : ℤ) : ℤ) : WithTop ℤ) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hn : m - (j : ℤ) ≠ 0 := by omega
    have hcast : ((m - (j : ℤ) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [meromorphicOrderAt_deriv_eq_sub_one hcast ih]
    congr 1
    omega

private theorem mero_iter {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f x) (j : ℕ) :
    MeromorphicAt (iteratedDeriv j f) x := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem order_sum_gt {x : ℂ} {s : Finset ℕ} {g : ℕ → ℂ → ℂ} {v : ℤ}
    (hg : ∀ i ∈ s, MeromorphicAt (g i) x)
    (hv : ∀ i ∈ s, (v : WithTop ℤ) < meromorphicOrderAt (g i) x) :
    (v : WithTop ℤ) < meromorphicOrderAt (∑ i ∈ s, g i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    apply lt_of_lt_of_le _ (meromorphicOrderAt_add (hg a (by simp))
      (MeromorphicAt.sum (fun i hi => hg i (by simp [hi]))))
    exact lt_min (hv a (by simp)) (ih (fun i hi => hg i (by simp [hi]))
      (fun i hi => hv i (by simp [hi])))

/-- A meromorphic solution of a homogeneous analytic linear ODE cannot have a pole
at an ordinary point, even when the equation is asserted only on a punctured germ. -/
theorem leading_vanishes_at_pole {f : ℂ → ℂ} {x : ℂ} {m : ℤ}
    (hm : m < 0) (ho : meromorphicOrderAt f x = m)
    (d : ℕ) (p : ℕ → ℂ → ℂ) (hp : ∀ j, AnalyticAt ℂ (p j) x)
    (ode : ∀ᶠ z in 𝓝[≠] x, (∑ j ∈ Finset.range (d+1), p j z * iteratedDeriv j f z) = 0) :
    p d x = 0 := by
  classical
  by_contra hn
  let g := fun j => p j * iteratedDeriv j f
  have hf : MeromorphicAt f x := meromorphicAt_of_meromorphicOrderAt_ne_zero (by
    rw [ho]; exact_mod_cast ne_of_lt hm)
  have hg (j : ℕ) : MeromorphicAt (g j) x := (hp j).meromorphicAt.mul (mero_iter hf j)
  have hterm (j : ℕ) : meromorphicOrderAt (g j) x =
      meromorphicOrderAt (p j) x + ((m - (j : ℤ) : ℤ) : WithTop ℤ) := by
    rw [show g j = p j * iteratedDeriv j f from rfl,
      meromorphicOrderAt_mul (hp j).meromorphicAt (mero_iter hf j), order_iteratedDeriv_of_pole hm ho]
  have hd : meromorphicOrderAt (g d) x = ((m - (d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hterm, (hp d).meromorphicOrderAt_eq, (hp d).analyticOrderAt_eq_zero.mpr hn]
    simp
  have hlt : meromorphicOrderAt (g d) x < meromorphicOrderAt (∑ i ∈ Finset.range d, g i) x := by
    rw [hd]
    apply order_sum_gt (fun i _ => hg i)
    intro j hj
    rw [hterm]
    apply lt_of_lt_of_le _ (le_add_of_nonneg_left (hp j).meromorphicOrderAt_nonneg)
    apply WithTop.coe_lt_coe.mpr
    have := Finset.mem_range.mp hj
    omega
  have hfull := meromorphicOrderAt_add_eq_left_of_lt
    (MeromorphicAt.sum (fun i (_ : i ∈ Finset.range d) => hg i)) hlt
  have hz : meromorphicOrderAt (g d + ∑ i ∈ Finset.range d, g i) x = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [ode] with z hz
    simpa [g, Finset.sum_range_succ, add_comm] using hz
  rw [hfull, hd] at hz
  exact WithTop.coe_ne_top hz

/-- If a nonzero polynomial differential operator kills a quotient near one point
of a connected domain, its genuine poles throughout that domain form a finite set. -/
theorem finite_poles_of_polynomial_ode {U : Set ℂ} (hU : IsPreconnected U)
    {o : ℂ} (ho : o ∈ U) {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A U) (hB : AnalyticOnNhd ℂ B U) (hB0 : B o ≠ 0)
    (d : ℕ) (p : ℕ → Polynomial ℂ) (hpd : p d ≠ 0)
    (ode : ∀ᶠ z in 𝓝[≠] o, (∑ j ∈ Finset.range (d+1),
      (p j).eval z * iteratedDeriv j (A / B) z) = 0) :
    Set.Finite {x ∈ U | B x = 0 ∧ A x ≠ 0} := by
  classical
  let L : ℂ → ℂ := ∑ j ∈ Finset.range (d+1), (fun z => (p j).eval z) * iteratedDeriv j (A / B)
  have hL : MeromorphicOn L U := by
    intro x hx
    apply MeromorphicAt.sum
    intro j _
    exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (p j)) x (Set.mem_univ x)).meromorphicAt.mul
      (mero_iter ((hA x hx).meromorphicAt.div (hB x hx).meromorphicAt) j)
  have hLo : meromorphicOrderAt L o = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (by simpa [L] using ode)
  have hBord : meromorphicOrderAt B o = 0 := by
    simp [(hB o ho).meromorphicOrderAt_eq, (hB o ho).analyticOrderAt_eq_zero.mpr hB0]
  apply (Polynomial.finite_setOfPred_isRoot hpd).subset
  rintro x ⟨hx, hBx, hAx⟩
  have hxL : meromorphicOrderAt L x = ⊤ := by
    by_contra hn
    exact hL.meromorphicOrderAt_ne_top_of_isPreconnected hU hx ho hn hLo
  have hbfin := hB.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected hU ho hx
    (show meromorphicOrderAt B o ≠ ⊤ by simp [hBord])
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp hbfin
  have hkpos : 0 < k := by
    have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos (hB x hx).meromorphicAt).mp
      (show Tendsto B (𝓝[≠] x) (𝓝 0) by simpa [← hBx] using
        ((hB x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto B (𝓝[≠] x) (𝓝 (B x))))
    simpa [← hk] using hpos
  have hordA : meromorphicOrderAt A x = 0 := by
    simp [(hA x hx).meromorphicOrderAt_eq, (hA x hx).analyticOrderAt_eq_zero.mpr hAx]
  have hquot : meromorphicOrderAt (A / B) x = ((-k : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_div (hA x hx).meromorphicAt (hB x hx).meromorphicAt, hordA, ← hk]
    simp
  apply leading_vanishes_at_pole (neg_lt_zero.mpr hkpos) hquot d (fun j z => (p j).eval z)
  · intro j
    exact AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (p j) x (Set.mem_univ x)
  · simpa [L] using meromorphicOrderAt_eq_top_iff.mp hxL

/-- A convergent P-recursive ordinary generating function is a D-finite analytic germ.
Convergence on the small pullback here includes convergence at a nonzero argument. -/
def H1 : Prop :=
  ∀ (b : ℕ → ℕ) (d : ℕ) (P : Fin (d + 1) → Polynomial ℤ),
    (∃ i, P i ≠ 0) →
    (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n : ℤ) * (b (n+i) : ℤ) = 0) →
    (∀ᶠ s : ℂ in 𝓝 0, Summable (fun n : ℕ => (b n : ℂ) * (s / (1+s^2))^n)) →
    let F : ℂ → ℂ := fun w => ∑' n : ℕ, (b n : ℂ) * w^n
    AnalyticAt ℂ F 0 ∧ ∃ (r : ℕ) (p : ℕ → Polynomial ℂ), p r ≠ 0 ∧
      ∀ᶠ w : ℂ in 𝓝[≠] 0, (∑ j ∈ Finset.range (r+1), (p j).eval w * iteratedDeriv j F w) = 0

/-- Local D-finiteness is preserved under the rational substitution s / (1+s²). -/
def H2 : Prop :=
  ∀ (F g : ℂ → ℂ), AnalyticAt ℂ F 0 →
    (∀ᶠ s : ℂ in 𝓝 0, g s = F (s / (1+s^2))) →
    (∃ (r : ℕ) (p : ℕ → Polynomial ℂ), p r ≠ 0 ∧
      ∀ᶠ w : ℂ in 𝓝[≠] 0, (∑ j ∈ Finset.range (r+1), (p j).eval w * iteratedDeriv j F w) = 0) →
    ∃ (h : ℕ) (q : ℕ → Polynomial ℂ), q h ≠ 0 ∧
      ∀ᶠ s : ℂ in 𝓝[≠] 0, (∑ j ∈ Finset.range (h+1), (q j).eval s * iteratedDeriv j g s) = 0

theorem main : H1 → H2 → OMA.R_oeis_a399659_R1.H3 := by
  intro h₁ h₂ b d P hp hrec A B hA hB hB0 hgen
  let F : ℂ → ℂ := fun w => ∑' n : ℕ, (b n : ℂ) * w^n
  obtain ⟨hF, hD⟩ := h₁ b d P hp hrec (hgen.mono (fun _ h => h.summable))
  have heq : ∀ᶠ s : ℂ in 𝓝 0, (A / B) s = F (s / (1+s^2)) :=
    hgen.mono (fun s h => h.tsum_eq.symm)
  obtain ⟨r,q,hq,hode⟩ := h₂ F (A / B) hF heq hD
  apply finite_poles_of_polynomial_ode (o := 0) _ (by simp) hA hB hB0 r q hq hode
  simpa [Metric.ball, dist_zero_right] using
    (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected

end OMA.R_oeis_a399659_R1_H3_R1
