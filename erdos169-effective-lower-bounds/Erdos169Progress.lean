import OMAStatements.S_erdos_169
import Mathlib.Combinatorics.HalesJewett
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting

/-!
# A lower limit for Erdős Problem 169

For the board's reciprocal-sum supremum f(k) and two-color van der Waerden number W(k),
the lower limit of f(k) / log W(k) is at least 1. The effective lower estimates
are 1 − 10/k^(1/4) for k ≥ 10,000 and 1 − 108/k^(1/3) for k ≥ 1,728,000.

Prepared for Darby Bailey McDonough with AI assistance. The definitions and open
problem statement are from Left to Solve (@shc261392). The modular digit-lifting
principle appears in A. Walker, arXiv:2203.06045, Proposition 1.1 and Theorem 1.2.
The proof here includes the near-interval-length cyclic sieve and harmonic estimate.
-/

section

open OMA.S_erdos_169 Finset

namespace Darby169.WFinite

/-- The board's exact interval and equality-to-first-color convention. -/
def good (k N : ℕ) : Prop :=
  ∀ c : ℕ → Bool, ∃ a d : ℕ, 0 < d ∧
    (∀ i < k, 1 ≤ a + i*d ∧ a + i*d ≤ N) ∧ ∀ i < k, c (a+i*d) = c a

/-- A finite upper bound exists by summing coordinates on a Hales--Jewett line.
The fixed sum supplies the start and the number of variable coordinates supplies the step. -/
theorem exists_good (k : ℕ) : ∃ N, good k N := by
  classical
  by_cases h0 : k=0
  · subst k
    exact ⟨0, fun _ => ⟨1,1,by decide,by simp,by simp⟩⟩
  have hpos : 0<k := Nat.pos_of_ne_zero h0
  obtain ⟨ι, hi, lines⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) Bool
  letI : Fintype ι := hi
  refine ⟨1+Fintype.card ι*k,?_⟩
  intro color
  obtain ⟨L,col,mono⟩ := lines (fun v => color (1+∑ j, (v j).val))
  let fixed : ι → ℕ := fun j => ((L.idxFun j).map Fin.val).getD 0
  let free := univ.filter (fun j : ι => L.idxFun j=none)
  let a := 1+∑ j, fixed j
  have hd : 0<free.card := by
    obtain ⟨j,hj⟩ := L.proper
    exact Finset.card_pos.mpr ⟨j,by simp [free,hj]⟩
  have eval (x : Fin k) : 1+∑ j : ι, (L x j).val = a+x.val*free.card := by
    have hj (j : ι) : (L x j).val = fixed j + if L.idxFun j=none then x.val else 0 := by
      cases he : L.idxFun j <;> simp [Combinatorics.Line.coe_apply, fixed, he]
    simp_rw [hj]
    rw [sum_add_distrib,←Finset.sum_filter]
    simp [a,free,Nat.mul_comm,Nat.add_assoc]
  have top (x : Fin k) : 1+∑ j : ι, (L x j).val ≤ 1+Fintype.card ι*k := by
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _j : ι, k := Finset.sum_le_sum (fun j _ => (L x j).isLt.le)
      _ = _ := by simp
  refine ⟨a,free.card,hd,?_,?_⟩
  · intro i hi
    rw [← eval ⟨i,hi⟩]
    exact ⟨by omega,top _⟩
  · intro i hi
    have hu := mono (⟨i,hi⟩ : Fin k)
    have hz := mono (⟨0,hpos⟩ : Fin k)
    change color (1+∑ j : ι, (L ⟨i,hi⟩ j).val) = col at hu
    change color (1+∑ j : ι, (L ⟨0,hpos⟩ j).val) = col at hz
    rw [eval] at hu hz
    simpa using hu.trans hz.symm

theorem board_W_good (k : ℕ) : good k (W k) :=
  Nat.sInf_mem (s := {N | good k N}) (exists_good k)

theorem le_board_W {k : ℕ} (hk : 0<k) : k ≤ W k := by
  obtain ⟨a,d,hd,h,_⟩ := board_W_good k (fun _ => false)
  have ha : 1≤a := by simpa using (h 0 hk).1
  have hl := (h (k-1) (by omega)).2
  have hm := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
  simp only [Nat.mul_one] at hm
  omega

theorem log_W_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.log (W k : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < W k by have := le_board_W (k:=k) (by omega); omega)

/-- A lower bound proportional to log W(k) gives the corresponding lower bound
on the ratio used in Erdős 169, including the case f(k)=∞. -/
theorem ratio_of_log_mul {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal (r * Real.log (W k:ℝ)) ≤ f k) :
    ENNReal.ofReal r ≤ f k / ENNReal.ofReal (Real.log (W k:ℝ)) := by
  have hp := log_W_pos hk
  have hmul : ENNReal.ofReal r * ENNReal.ofReal (Real.log (W k:ℝ)) ≤ f k := by
    simpa only [ENNReal.ofReal_mul hr] using h
  have he := ENNReal.div_le_div_right hmul (ENNReal.ofReal (Real.log (W k:ℝ)))
  simpa only [ENNReal.mul_div_cancel_right (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
      ENNReal.ofReal_ne_top] using he

end Darby169.WFinite

end

section

namespace Erdos169.Sieve

/-- Dirichlet approximation with reduced numerator and denominator, in
integer form including the stronger factor Q+1. -/
theorem exists_reduced_step {b Q : ℕ} (hb : 0 < b) (hQ : 0 < Q) (d : ℤ) :
    ∃ (a : ℤ) (q : ℕ), 0 < q ∧ q ≤ Q ∧ IsCoprime a (q : ℤ) ∧
      |(q : ℤ) * d - a * (b : ℤ)| * ((Q : ℤ) + 1) ≤ (b : ℤ) := by
  obtain ⟨t, ht, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le
    ((d : ℝ) / (b : ℝ)) hQ
  refine ⟨t.num, t.den, t.pos, hd, ?_, ?_⟩
  · exact Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa [Int.gcd, Nat.Coprime] using t.reduced)
  · have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have htR : (0 : ℝ) < t.den := by exact_mod_cast t.pos
    have hQR : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    rw [Rat.cast_def] at ht
    have hdiff : (d : ℝ) / b - t.num / (t.den : ℝ) =
        ((t.den : ℝ) * d - t.num * (b : ℝ)) / ((b : ℝ) * t.den) := by
      field_simp
    rw [hdiff, abs_div, abs_of_pos (mul_pos hbR htR)] at ht
    have hcross := (div_le_div_iff₀ (mul_pos hbR htR) (mul_pos hQR htR)).mp ht
    rw [← mul_assoc, one_mul] at hcross
    have h := (mul_le_mul_iff_left₀ htR).mp hcross
    exact_mod_cast h


end Erdos169.Sieve

end

section

namespace Erdos169.Sieve

/-- An arithmetic progression of at least m terms, with signed step prime to m,
hits every specified residue. The witness index is in the first m terms. -/
theorem progression_hits_residue {m k : ℕ} (hm : 0 < m) (hk : m ≤ k)
    (a e r : ℤ) (he : IsCoprime e (m : ℤ)) :
    ∃ i : ℕ, i < m ∧ i < k ∧ a + (i : ℤ) * e ≡ r [ZMOD (m : ℤ)] := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let v : ZMod m := ((r : ZMod m) - (a : ZMod m)) * (e : ZMod m)⁻¹
  refine ⟨v.val, v.val_lt, lt_of_lt_of_le v.val_lt hk, ?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  dsimp [v]
  rw [mul_assoc, ZMod.coe_int_inv_mul_eq_one he, mul_one, add_sub_cancel]

/-- The signed step from a reduced approximation is a unit modulo every
power of a divisor of q when b is one modulo that divisor. -/
theorem reduced_step_coprime_power {p q : ℕ} {a d b : ℤ} (h : ℕ)
    (ha : IsCoprime a (q : ℤ)) (hpq : p ∣ q)
    (hb : b ≡ 1 [ZMOD (p : ℤ)]) :
    IsCoprime ((q : ℤ) * d - a * b) ((p ^ h : ℕ) : ℤ) := by
  have hpqZ : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpq
  have hap : IsCoprime a (p : ℤ) := ha.of_isCoprime_of_dvd_right hpqZ
  have hau := (ZMod.coe_int_isUnit_iff_isCoprime a p).mpr hap.symm
  have hq := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mpr hpqZ
  have hb' := (ZMod.intCast_eq_intCast_iff b 1 p).mpr hb
  have hs : IsUnit ((((q : ℤ) * d - a * b : ℤ) : ZMod p)) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, hq, hb', Int.cast_one,
      zero_mul, mul_one, zero_sub]
    exact hau.neg
  have hz := ((ZMod.coe_int_isUnit_iff_isCoprime _ p).mp hs).symm
  rw [Nat.cast_pow]
  exact hz.pow_right


end Erdos169.Sieve

end

section

namespace F169.Sieve

/-- A modular step smaller in absolute value than the omitted interval is an
ordinary signed step throughout the retained interval. -/
theorem no_wrap {b N e x y : ℤ}
    (hx : 1 ≤ x ∧ x ≤ N) (hy : 1 ≤ y ∧ y ≤ N)
    (he : |e| < b - N) (h : y ≡ x + e [ZMOD b]) : y = x + e := by
  obtain ⟨lo, hi⟩ := abs_lt.mp he
  have hb : 0 < b := by omega
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h
  rcases lt_trichotomy t 0 with neg|eq|pos
  · have hm := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hb.le
    simp only [mul_neg, mul_one] at hm
    omega
  · simpa [eq] using ht.symm
  · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hb.le
    simp only [mul_one] at hm
    omega

/-- A finite modular orbit segment remaining in the retained interval is an
ordinary arithmetic progression of signed step e. -/
theorem no_wrap_orbit {b N e : ℤ} {h : ℕ} (a : ℕ → ℤ)
    (he : |e| < b - N) (bounds : ∀ i ≤ h, 1 ≤ a i ∧ a i ≤ N)
    (step : ∀ i < h, a (i+1) ≡ a i + e [ZMOD b]) :
    ∀ i ≤ h, a i = a 0 + (i : ℤ)*e := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have eq := no_wrap (bounds i (by omega)) (bounds (i+1) hi) he (step i (by omega))
    rw [eq, ih (by omega), Nat.cast_succ]
    ring

/-- An interval of m consecutive indices of an arithmetic progression with
invertible step modulo m covers every residue class. -/
theorem residue_hit {m : ℕ} [NeZero m] (x r e : ZMod m) (he : IsUnit e) :
    ∃ i : ℕ, i < m ∧ x + (i : ZMod m)*e = r := by
  obtain ⟨v, rfl⟩ := he
  let t : ZMod m := (r-x) * (↑(v⁻¹) : ZMod m)
  refine ⟨t.val, ZMod.val_lt t, ?_⟩
  rw [ZMod.natCast_zmod_val]
  simp [t, mul_assoc]

/-- No orbit with a nonwrapping invertible step can remain inside the
sieved interval for as many terms as the sieve modulus. -/
theorem sieved_orbit_impossible {b N e : ℤ} {m h : ℕ} [NeZero m]
    (a : ℕ → ℤ) (r : ZMod m) (he : |e| < b-N)
    (unitStep : IsUnit (e : ZMod m)) (longEnough : m ≤ h+1)
    (bounds : ∀ i ≤ h, 1 ≤ a i ∧ a i ≤ N)
    (step : ∀ i < h, a (i+1) ≡ a i + e [ZMOD b])
    (hOmit : ∀ i ≤ h, (a i : ZMod m) ≠ r) : False := by
  obtain ⟨i, hi, hit⟩ := residue_hit (a 0 : ZMod m) r (e : ZMod m) unitStep
  have ih : i ≤ h := by omega
  apply hOmit i ih
  rw [no_wrap_orbit a he bounds step i ih]
  simpa using hit

end F169.Sieve

end

section

namespace F169.Transfer

/-- Unwrap the subsequence of orbit indices 0,q,...,tq. -/
theorem unwrap_stride {k q t : ℕ} {a b N d : ℤ} (s : ℕ → ℤ)
    (long : t*q < k)
    (small : |(q : ℤ)*d-a*b| < b-N)
    (bounds : ∀ i < k, 1 ≤ s i ∧ s i ≤ N)
    (orbit : ∀ i < k, s i ≡ s 0 + (i : ℤ)*d [ZMOD b]) :
    ∀ i ≤ t, s (i*q) = s 0 + (i : ℤ)*((q : ℤ)*d-a*b) := by
  have ok {i : ℕ} (hi : i ≤ t) : i*q < k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right q hi) long
  have steps (i : ℕ) (hi : i < t) :
      s ((i+1)*q) ≡ s (i*q) + ((q : ℤ)*d-a*b) [ZMOD b] := by
    apply (orbit _ (ok (by omega))).trans
    apply Int.ModEq.trans _ ((orbit _ (ok (by omega))).symm.add_right _)
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-a,?_⟩
    push_cast
    ring
  simpa using F169.Sieve.no_wrap_orbit (h:=t) (fun i => s (i*q)) small
    (fun i hi => bounds _ (ok hi)) steps

/-- Eliminates the nontrivial denominator case, using one retained sieve prime
power. The q=1 alternative gives an ordinary signed progression at every index. -/
theorem reduced_alternative {k q : ℕ} {a b N d : ℤ} (s : ℕ → ℤ) (hq : 0 < q)
    (red : IsCoprime a (q : ℤ))
    (small : |(q : ℤ)*d-a*b| < b-N)
    (bounds : ∀ i < k, 1 ≤ s i ∧ s i ≤ N)
    (orbit : ∀ i < k, s i ≡ s 0 + (i : ℤ)*d [ZMOD b])
    (sieve : 1 < q → ∃ (p h : ℕ) (r : ℤ), 0 < p^h ∧ p ∣ q ∧
      b ≡ 1 [ZMOD (p : ℤ)] ∧ (p^h-1)*q < k ∧
      ∀ i < k, ¬ s i ≡ r [ZMOD ((p^h : ℕ) : ℤ)]) :
    q = 1 ∧ ∀ i < k, s i = s 0 + (i : ℤ)*(d-a*b) := by
  have one : q = 1 := by
    by_contra h
    obtain ⟨p,hpow,r,hm,hpq,hb,long,hOmit⟩ := sieve (by omega)
    have cop := Erdos169.Sieve.reduced_step_coprime_power (d:=d) hpow red hpq hb
    obtain ⟨i, hi, _, hit⟩ := Erdos169.Sieve.progression_hits_residue hm (le_refl _)
      (s 0) ((q : ℤ)*d-a*b) r cop
    have lt := lt_of_le_of_lt (Nat.mul_le_mul_right q (show i ≤ p^hpow-1 by omega)) long
    apply hOmit _ lt
    rwa [unwrap_stride s long small bounds orbit i (by omega)]
  refine ⟨one,?_⟩
  subst q
  intro i hi
  simpa using unwrap_stride (t:=i) s (by simpa using hi) small bounds orbit i le_rfl

/-- On a nonconstant residue step, the residual signed ordinary step is
nonzero. Hence an underlying alphabet excluding signed ordinary progressions
cannot retain the modular orbit. -/
theorem exclude_cyclic_orbit {k q : ℕ} {a b N d : ℤ} (s : ℕ → ℤ)
    (hq : 0 < q) (hd : 0 < d ∧ d < b) (red : IsCoprime a (q : ℤ))
    (small : |(q : ℤ)*d-a*b| < b-N)
    (bounds : ∀ i < k, 1 ≤ s i ∧ s i ≤ N)
    (orbit : ∀ i < k, s i ≡ s 0 + (i : ℤ)*d [ZMOD b])
    (sieve : 1 < q → ∃ (p h : ℕ) (r : ℤ), 0 < p^h ∧ p ∣ q ∧
      b ≡ 1 [ZMOD (p : ℤ)] ∧ (p^h-1)*q < k ∧
      ∀ i < k, ¬ s i ≡ r [ZMOD ((p^h : ℕ) : ℤ)])
    (noOrdinary : ∀ e : ℤ, e ≠ 0 → ¬ ∀ i < k, s i = s 0 + (i : ℤ)*e) : False := by
  obtain ⟨_, form⟩ := reduced_alternative s hq red small bounds orbit sieve
  apply noOrdinary (d-a*b) _ form
  have hb : 0 ≤ b := by omega
  by_cases ha : a ≤ 0
  · have hm := mul_le_mul_of_nonneg_right ha hb
    simp only [zero_mul] at hm
    omega
  · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hb
    simp only [one_mul] at hm
    omega

end F169.Transfer

end

section

namespace F169.Transfer

/-- A signed modular orbit in the short-gap interval contradicts the ordinary
progression exclusion, provided one selected prime-power residue has been
deleted for each possible denominator in the Dirichlet range. -/
theorem exclude_with_dirichlet {k Q b N : ℕ} {d : ℤ} (s : ℕ → ℤ)
    (hQ : 0 < Q) (hb : 0 < b) (hd : 0 < d ∧ d < b)
    (gap : (b : ℤ) < ((b : ℤ)-N)*((Q : ℤ)+1))
    (bounds : ∀ i < k, 1 ≤ s i ∧ s i ≤ N)
    (orbit : ∀ i < k, s i ≡ s 0 + (i : ℤ)*d [ZMOD (b : ℤ)])
    (sieve : ∀ q : ℕ, 1 < q → q ≤ Q → ∃ (p h : ℕ) (r : ℤ), 0 < p^h ∧ p ∣ q ∧
      (b : ℤ) ≡ 1 [ZMOD (p : ℤ)] ∧ (p^h-1)*q < k ∧
      ∀ i < k, ¬ s i ≡ r [ZMOD ((p^h : ℕ) : ℤ)])
    (noOrdinary : ∀ e : ℤ, e ≠ 0 → ¬ ∀ i < k, s i = s 0 + (i : ℤ)*e) : False := by
  obtain ⟨a, q, hq, hqQ, red, err⟩ := Erdos169.Sieve.exists_reduced_step hb hQ d
  have positive : (0 : ℤ) < (Q : ℤ) + 1 := by positivity
  have small := (mul_lt_mul_iff_left₀ positive).mp (lt_of_le_of_lt err gap)
  exact exclude_cyclic_orbit s hq hd red small bounds orbit (fun hh => sieve q hh hqQ) noOrdinary

/-- Simpler fixed-parameter sieve: omit one residue modulo q^Q for every
integer q from 2 through Q. The exponent has no dependence on q or on k. -/
theorem exclude_with_fixed_power {k Q b N : ℕ} {d : ℤ} (s : ℕ → ℤ)
    (hQ : 0 < Q) (hb : 0 < b) (hd : 0 < d ∧ d < b)
    (long : Q^(Q+1) < k)
    (gap : (b : ℤ) < ((b : ℤ)-N)*((Q : ℤ)+1))
    (baseOne : ∀ q : ℕ, 1 < q → q ≤ Q → (b : ℤ) ≡ 1 [ZMOD (q : ℤ)])
    (bounds : ∀ i < k, 1 ≤ s i ∧ s i ≤ N)
    (orbit : ∀ i < k, s i ≡ s 0 + (i : ℤ)*d [ZMOD (b : ℤ)])
    (omits : ∀ q : ℕ, 1 < q → q ≤ Q → ∃ r : ℤ,
      ∀ i < k, ¬ s i ≡ r [ZMOD ((q^Q : ℕ) : ℤ)])
    (noOrdinary : ∀ e : ℤ, e ≠ 0 → ¬ ∀ i < k, s i = s 0 + (i : ℤ)*e) : False := by
  apply exclude_with_dirichlet s hQ hb hd gap bounds orbit _ noOrdinary
  intro q hq hqQ
  obtain ⟨r, hr⟩ := omits q hq hqQ
  refine ⟨q, Q, r, pow_pos (by omega) Q, dvd_rfl, baseOne q hq hqQ, ?_, hr⟩
  apply lt_of_le_of_lt _ long
  calc
    (q^Q - 1)*q ≤ q^Q*q := Nat.mul_le_mul_right q (Nat.sub_le _ _)
    _ = q^(Q+1) := (pow_succ q Q).symm
    _ ≤ Q^(Q+1) := Nat.pow_le_pow_left hqQ _

end F169.Transfer

end

section

namespace Erdos169
open Finset
/-- Translating the sieve residues can remove at most their uniform share
from an arbitrary finite input, even when its residues are highly biased. -/
theorem exists_sparse_translate {α G : Type*} [Fintype G] [AddGroup G] [DecidableEq G]
    (A : Finset α) (H : Finset G) (f : α → G) :
    ∃ t : G, Fintype.card G * (A.filter (fun x => f x + t ∈ H)).card ≤
      A.card * H.card := by
  classical
  let z (t : G) := (A.filter fun x => f x + t ∈ H).card
  have hf (x : α) : (∑ t : G, if f x + t ∈ H then 1 else 0 : ℕ) = H.card := by
    calc
      _ = ∑ u : G, if u ∈ H then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addLeft (f x)) _ _ (fun _ => rfl)
      _ = H.card := by simp
  have total : ∑ t : G, z t = A.card * H.card := by
    simp only [z, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [hf]
  by_contra! hn
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun (t : G) _ => hn t)
  change (∑ _t : G, A.card*H.card) < ∑ t : G, Fintype.card G * z t at hh
  have summed : (∑ t : G, Fintype.card G * z t) = Fintype.card G * (A.card * H.card) := by
    rw [← Finset.mul_sum, total]
  simpa [summed] using hh

/-- The deletions for different moduli may be chosen independently against the
same A, and their union costs at most the sum of their marginal densities. -/
theorem sparse_translates {α ι : Type*} [DecidableEq α] [Fintype ι]
    (G : ι → Type*) [∀ i, Fintype (G i)] [∀ i, AddGroup (G i)] [∀ i, DecidableEq (G i)]
    (A : Finset α) (H : ∀ i, Finset (G i)) (f : ∀ i, α → G i) :
    ∃ t : ∀ i, G i,
      (((Finset.univ.biUnion (fun i => A.filter (fun x => f i x + t i ∈ H i))).card : ℚ)
        ≤ ∑ i, (A.card : ℚ) * (H i).card / Fintype.card (G i)) := by
  classical
  choose t ht using fun i => exists_sparse_translate A (H i) (f i)
  refine ⟨t, ?_⟩
  let D (i : ι) := A.filter fun x => f i x + t i ∈ H i
  have bound (i : ι) : (D i).card ≤ (A.card : ℚ) * (H i).card / Fintype.card (G i) := by
    apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℚ) < (Fintype.card (G i) : ℚ))).mpr
    rw [mul_comm]
    exact_mod_cast ht i
  calc
    _ ≤ ((∑ i, (D i).card : ℕ) : ℚ) := by exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := D))
    _ = ∑ i, ((D i).card : ℚ) := by push_cast; rfl
    _ ≤ _ := Finset.sum_le_sum (fun i _ => bound i)


end Erdos169

end

section

namespace Erdos169
open Finset

private theorem fixed_sieve_cost (Q : ℕ) : Q*(Q-1) ≤ 2^Q := by
  obtain h | h := le_or_gt Q 2
  · interval_cases Q <;> decide
  induction Q, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    calc
      (n+1)*(n+1-1) = n*(n+1) := by simp [Nat.mul_comm]
      _ ≤ n*(2*(n-1)) := Nat.mul_le_mul_left n (by omega)
      _ = (n*(n-1))*2 := by ring
      _ ≤ 2^n*2 := Nat.mul_le_mul_right 2 ih

/-- For fixed Q the interval transfer retains a share at least 1−1/Q
once k is above the explicit finite threshold Q^(Q+1). -/
theorem fixed_sieve_transfer (k Q b N : ℕ) (hQ : 2 ≤ Q) (hb : 0 < b)
    (gap : (b : ℤ) < ((b : ℤ)-N)*((Q : ℤ)+1))
    (baseOne : ∀ q : ℕ, 1 < q → q ≤ Q → (b : ℤ) ≡ 1 [ZMOD (q : ℤ)])
    (long : Q^(Q+1) < k)
    (A : Finset ℤ) (bounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (free : ∀ a v : ℤ, v ≠ 0 → ¬ ∀ j < k, a + (j : ℤ)*v ∈ A) :
    ∃ S ⊆ A, (1-1/(Q:ℝ)) * A.card ≤ (S.card : ℝ) ∧
      ∀ (s : ℕ → ℤ) (d : ℤ), 0 < d → d < b → (∀ j < k, s j ∈ S) →
        ¬ ∀ j < k, s j ≡ s 0 + (j : ℤ)*d [ZMOD (b : ℤ)] := by
  classical
  let m (i : Fin (Q-1)) := (i.val+2)^Q
  letI (i : Fin (Q-1)) : NeZero (m i) := ⟨by dsimp [m]; positivity⟩
  let H (i : Fin (Q-1)) : Finset (ZMod (m i)) := {0}
  obtain ⟨t, ht⟩ := sparse_translates (fun i => ZMod (m i)) A H (fun i x => (x : ZMod (m i)))
  let D (i : Fin (Q-1)) : Finset ℤ := A.filter fun (x : ℤ) => (x : ZMod (m i)) + t i ∈ H i
  let bad := univ.biUnion D
  have sub : bad ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  refine ⟨A \ bad, sdiff_subset, ?_, ?_⟩
  · have hbnd : (bad.card : ℚ) ≤ (A.card : ℚ)/Q := calc
      _ ≤ ∑ i : Fin (Q-1), (A.card : ℚ) * (H i).card / Fintype.card (ZMod (m i)) := ht
      _ ≤ ∑ _ : Fin (Q-1), (A.card : ℚ)/(2^Q) := by
        apply sum_le_sum
        intro i _
        simp only [H, card_singleton, Nat.cast_one, mul_one, ZMod.card]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact_mod_cast Nat.pow_le_pow_left (show 2 ≤ i.val + 2 by omega) Q
      _ ≤ (A.card : ℚ)/Q := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpow : (Q:ℚ)*(↑(Q-1) : ℚ) ≤ (2:ℚ)^Q := by exact_mod_cast fixed_sieve_cost Q
        have hpos : (0:ℚ)<Q := by exact_mod_cast (show 0<Q by omega)
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hpow (show (0:ℚ) ≤ A.card by positivity)]
    have hnat : bad.card * Q ≤ A.card := by
      exact_mod_cast (le_div_iff₀ (show (0:ℚ) < Q by exact_mod_cast (show 0<Q by omega))).mp hbnd
    have hh : (bad.card : ℝ) ≤ (A.card : ℝ)/Q := by
      apply (le_div_iff₀ (by exact_mod_cast (show 0<Q by omega) : (0:ℝ) < Q)).mpr
      exact_mod_cast hnat
    have card := Finset.card_sdiff_add_card_eq_card sub
    have hcard : ((A \ bad).card : ℝ) + (bad.card : ℝ) = A.card := by exact_mod_cast card
    rw [sub_mul,one_mul,one_div,← div_eq_inv_mul]
    linarith
  · intro s d hd hd' incl orbit
    have orig j (hj : j < k) := (Finset.mem_sdiff.mp (incl j hj)).1
    apply F169.Transfer.exclude_with_fixed_power s (by omega) hb ⟨hd,hd'⟩ long gap baseOne
      (fun j hj => bounds _ (orig j hj)) orbit
    · intro q hq hq'
      let i : Fin (Q-1) := ⟨q-2,by omega⟩
      have hmi : m i = q^Q := by dsimp [m,i]; rw [Nat.sub_add_cancel (by omega : 2 ≤ q)]
      refine ⟨ZMod.cast (R := ℤ) (-t i), ?_⟩
      intro j hj hmod
      rw [← hmi] at hmod
      have hz := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
      rw [ZMod.intCast_zmod_cast] at hz
      apply (Finset.mem_sdiff.mp (incl j hj)).2
      apply mem_biUnion.mpr
      refine ⟨i, mem_univ i, mem_filter.mpr ⟨orig j hj, ?_⟩⟩
      dsimp [H]; simp [hz]
    · intro e he hall
      apply free (s 0) e he
      intro j hj
      rw [← hall j hj]
      exact orig j hj

end Erdos169

end

section

namespace Erdos169
open Finset

/-- A translate anchored at one of S's own elements attains at least
the uniform mean for every decreasing weight on standard representatives. -/
theorem monotone_cyclic_anchor {b : ℕ} [NeZero b]
    (S : Finset (ZMod b)) (hS : S.Nonempty) (w : ℕ → ℝ) (hw : Antitone w) :
    ∃ u ∈ S, (S.card : ℝ) * ∑ y : ZMod b, w y.val ≤
      (b : ℝ) * ∑ x ∈ S, w (x-u).val := by
  classical
  let z (t : ZMod b) := ∑ x ∈ S, w (x+t).val
  have coeff (x : ZMod b) : ∑ t : ZMod b, w (x+t).val = ∑ y : ZMod b, w y.val :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have total : ∑ t : ZMod b, z t = (S.card : ℝ) * ∑ y : ZMod b, w y.val := by
    simp only [z]
    rw [sum_comm]
    simp [coeff]
  obtain ⟨t, ht⟩ : ∃ t : ZMod b, (S.card : ℝ)* ∑ y : ZMod b, w y.val ≤ (b : ℝ)*z t := by
    by_contra! hn
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun (t : ZMod b) _ => hn t)
    have hl : (∑ t : ZMod b, (b:ℝ)*z t) = (b:ℝ) * ((S.card:ℝ)*∑ y : ZMod b, w y.val) := by
      rw [← mul_sum,total]
    simp [hl] at hh
  obtain ⟨u, hu, hmin⟩ := S.exists_min_image (fun x => (x+t).val) hS
  refine ⟨u,hu,ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply sum_le_sum
  intro x hx
  apply hw
  have hv := hmin x hx
  have hz : (((x+t).val-(u+t).val:ℕ):ZMod b) = x-u := by
    rw [Nat.cast_sub hv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel
  rw [← hz, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (x+t).val_lt)]
  exact Nat.sub_le _ _

theorem harmonic_cyclic_anchor {b : ℕ} [NeZero b] (S : Finset (ZMod b)) (hS : S.Nonempty) :
    ∃ u ∈ S, (S.card : ℝ) * (∑ i : Fin b, 1/((i.val:ℝ)+1)) ≤
      (b:ℝ) * ∑ x ∈ S, 1/(((x-u).val:ℝ)+1) := by
  let w : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hw : Antitone w := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have sumEq : (∑ i : Fin b, w i.val) = ∑ x : ZMod b, w x.val := by
    apply Fintype.sum_equiv (ZMod.finEquiv b).toEquiv
    intro i
    cases b with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  obtain ⟨u,hu,ineq⟩ := monotone_cyclic_anchor S hS w hw
  refine ⟨u,hu,?_⟩
  change (S.card : ℝ) * (∑ i : Fin b, w i.val) ≤ (b:ℝ)* ∑ x ∈ S, w (x-u).val
  rwa [sumEq]

end Erdos169

end

section

/-! The finite radix mass estimates are extracted from the preceding Erdős 169
formalization and isolated in this namespace so other proved modules coexist. -/

namespace Erdos169.RadixAux

/-- A progression with positive natural common difference, as in the board statement. -/
abbrev PositiveAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ A

def words (b : ℕ) (D : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => ((words b D n) ×ˢ D).image (fun p => b * p.1 + p.2)


end Erdos169.RadixAux
namespace Erdos169.RadixAux

/-- The mass of nonzero radix words, shifted by one to positive denominators. -/
noncomputable def coeff (q : ℕ) : ℝ := if q = 0 then 0 else 1 / (q + 1 : ℝ)
noncomputable def weight (S : Finset ℕ) : ℝ := ∑ q ∈ S, coeff q

theorem layer {b : ℕ} {S D : Finset ℕ} (hb : 0 < b)
    (hs : 0 ∈ S) (hd : ∀ d ∈ D, d < b) :
    weight D + ((D.card : ℝ) / b) * weight S ≤
      weight ((S ×ˢ D).image (fun p => b * p.1 + p.2)) := by
  classical
  have inj : Set.InjOn (fun p : ℕ × ℕ => b*p.1+p.2) (↑(S ×ˢ D) : Set (ℕ × ℕ)) := by
    rintro ⟨x,d⟩ h ⟨y,e⟩ hh he
    have hd' := hd d (Finset.mem_product.mp h).2
    have he' := hd e (Finset.mem_product.mp hh).2
    change b*x+d=b*y+e at he
    have eqd := congrArg (· % b) he
    simp [Nat.mod_eq_of_lt hd', Nat.mod_eq_of_lt he'] at eqd
    have eqx : x=y := Nat.eq_of_mul_eq_mul_left hb (by omega)
    exact Prod.ext eqx eqd
  have hr (q : ℕ) : (if q = 0 then weight D else 0) + (D.card : ℝ)/b * coeff q
       ≤ ∑ d ∈ D, coeff (b*q+d) := by
    by_cases hq : q = 0
    · simp [hq, coeff, weight]
    · have basepos : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [if_neg hq, zero_add]
      calc
        _ = ∑ _d ∈ D, (1 / (b : ℝ)) * coeff q := by simp; ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro d hmem
          have nonzero : b*q+d ≠ 0 := by have := Nat.mul_pos hb (Nat.pos_of_ne_zero hq); omega
          have bound : (b*q+d+1 : ℕ) ≤ b*(q+1) := by
            rw [Nat.mul_add]; have := hd d hmem; omega
          rw [coeff, if_neg hq, coeff, if_neg nonzero]
          push_cast
          rw [one_div_mul_one_div]
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast bound
  unfold weight
  rw [Finset.sum_image inj, Finset.sum_product]
  calc
    _ = ∑ q ∈ S, ((if q = 0 then weight D else 0) + (D.card : ℝ)/b * coeff q) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [hs, weight]
    _ ≤ _ := Finset.sum_le_sum (fun q _ => hr q)

/-- A bounded sequence cannot gain by a fixed positive amount at every step. -/
theorem bounded_recurrence {u : ℕ → ℝ} {a r B : ℝ} (hr : r ≤ 1)
    (upper : ∀ n, u n ≤ B) (step : ∀ n, a + r * u n ≤ u (n+1)) : a ≤ (1-r)*B := by
  by_contra! neg
  let e := a-(1-r)*B
  have he : 0 < e := by dsimp [e]; linarith
  have inc (n : ℕ) : u n+e ≤ u (n+1) := by
    have hx := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (upper n))
    dsimp [e]; nlinarith [step n]
  have grow (n : ℕ) : u 0 + (n : ℝ)*e ≤ u n := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith [inc n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((B-u 0)/e)
  have h := (div_lt_iff₀ he).mp hn
  linarith [grow n,upper n]

end Erdos169.RadixAux

namespace Erdos169.RadixAux

open OMA.S_erdos_169

theorem words_zero {D : Finset ℕ} (h : 0 ∈ D) (b n : ℕ) : 0 ∈ words b D n := by
  induction n with
  | zero => simp [words]
  | succ n ih => exact Finset.mem_image.mpr ⟨(0,0), Finset.mem_product.mpr ⟨ih,h⟩, by simp⟩

/-- Pass from a finite word set on zero-based indices to its positive translate. -/
theorem bounded_weight {S : Finset ℕ} {k : ℕ} (hk : 0 < k) (h0 : 0 ∈ S)
    (free : ¬ HasAP (S : Set ℕ) k) (hfin : f k ≠ ⊤) : weight S ≤ (f k).toReal - 1 := by
  classical
  let P := S.image (· + 1)
  have pos (n : ℕ) (hn : n ∈ P) : 0 < n := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hn
    omega
  have safe : ¬ HasAP (P : Set ℕ) k := by
    rintro ⟨a,d,hd,H⟩
    have ha : 0 < a := pos a (by simpa using H 0 hk)
    apply free
    refine ⟨a-1,d,hd,?_⟩
    intro i hi
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp (H i hi)
    change z+1=a+i*d at e
    have eq : a-1+i*d=z := by omega
    simpa [eq] using hz
  have hmass : (∑ n ∈ P, (1:ENNReal)/n) ≤ f k := by
    have hh : (∑' n : (P : Set ℕ), (1:ENNReal)/(n:ℕ)) ≤ f k :=
      le_iSup_of_le (P : Set ℕ) (le_iSup_of_le ⟨pos,safe⟩ le_rfl)
    rw [tsum_fintype] at hh
    exact (Finset.sum_finset_coe (fun n : ℕ => (1:ENNReal)/n) P).symm.le.trans hh
  have bound : (∑ n ∈ P, (1:ℝ)/n) ≤ (f k).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine le_trans (Finset.sum_le_sum ?_) hmass
    intro i hi
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (pos i hi))]
    simp
  have parts (n : ℕ) : (1:ℝ)/((n:ℝ)+1) = (if n=0 then 1 else 0) + coeff n := by
    by_cases h : n=0 <;> simp [h,coeff]
  dsimp only [P] at bound
  rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)] at bound
  simp only [Nat.cast_add, Nat.cast_one, parts, Finset.sum_add_distrib] at bound
  simpa [weight,h0] using (le_sub_iff_add_le.mpr (by simpa [add_comm,h0] using bound) :
    (∑ n ∈ S, coeff n) ≤ (f k).toReal - 1)


end Erdos169.RadixAux

end

section

namespace Erdos169
open Finset Erdos169.RadixAux OMA.S_erdos_169

private theorem residue_words_free {b k : ℕ} [NeZero b] (hk : 2 ≤ k)
    (D : Finset ℕ) (low : ∀ x ∈ D, x < b)
    (modfree : ∀ a d : ZMod b, d ≠ 0 →
      ¬ ∀ j < k, ∃ x ∈ D, (x : ZMod b) = a + (j:ZMod b)*d)
    (n : ℕ) : ¬ HasAP ((words b D n : Finset ℕ) : Set ℕ) k := by
  induction n with
  | zero =>
    rintro ⟨a,d,hd,H⟩
    have H1 := H 1 (by omega)
    simp [words] at H1
    omega
  | succ n ih =>
    rintro ⟨a,d,hd,H⟩
    have decomp (j : ℕ) (hj : j < k) :
      ∃ y ∈ words b D n, ∃ x ∈ D, b*y+x = a+j*d := by
      obtain ⟨⟨y,x⟩, hp, h⟩ := mem_image.mp (H j hj)
      exact ⟨y,(mem_product.mp hp).1,x,(mem_product.mp hp).2,h⟩
    by_cases hz : (d : ZMod b) = 0
    · have dvd := (ZMod.natCast_eq_zero_iff d b).mp hz
      obtain ⟨v,hv⟩ := dvd
      have hb : 0 < b := NeZero.pos b
      apply ih
      refine ⟨a/b,v,by by_contra! he; simp_all,?_⟩
      intro j hj
      obtain ⟨y,hy,x,hx,h⟩ := decomp j hj
      rw [hv] at h
      have z := congrArg (fun t : ℕ => t/b) h
      have form : j*(b*v) = (j*v)*b := by ring
      simp only [form] at z
      rw [Nat.add_comm (b*y), Nat.mul_comm b y, Nat.add_mul_div_right _ _ hb,
          Nat.div_eq_of_lt (low x hx), zero_add, Nat.add_mul_div_right _ _ hb] at z
      rwa [← z]
    · apply modfree (a:ZMod b) (d:ZMod b) hz
      intro j hj
      obtain ⟨y,_,x,hx,h⟩ := decomp j hj
      refine ⟨x,hx,?_⟩
      simpa using congrArg (fun t : ℕ => (t : ZMod b)) h

/-- Harmonic lower bound directly on the board's f. The top case is
explicit because ENNReal.toReal sends infinity to zero. -/
theorem cyclic_harmonic_lift {b k : ℕ} [NeZero b] (hk : 2 ≤ k)
    (S : Finset (ZMod b)) (hne : S.Nonempty)
    (free : ∀ a d : ZMod b, d ≠ 0 → ¬ ∀ j < k, a+(j:ZMod b)*d ∈ S) :
    f k = ⊤ ∨
    (S.card:ℝ)*((∑ i : Fin b, 1/((i.val:ℝ)+1)) - 1) ≤
      ((b:ℝ)-S.card)*(f k).toReal := by
  classical
  by_cases hfin : f k = ⊤
  · exact Or.inl hfin
  right
  obtain ⟨u,hu,anchor⟩ := harmonic_cyclic_anchor S hne
  let φ (x : ZMod b) : ℕ := (x-u).val
  let D := S.image φ
  have inj : Function.Injective φ := fun x y h => sub_left_inj.mp (ZMod.val_injective b h)
  have cardD : D.card = S.card := card_image_of_injective _ inj
  have zeroD : 0 ∈ D := mem_image.mpr ⟨u,hu,by simp [φ]⟩
  have low (x) (hx : x ∈ D) : x < b := by obtain ⟨y,_,rfl⟩ := mem_image.mp hx; exact (y-u).val_lt
  have modfree (a d : ZMod b) (hd : d ≠ 0)
      (H : ∀ j < k, ∃ x ∈ D, (x:ZMod b) = a + (j:ZMod b)*d) : False := by
    apply free (a+u) d hd
    intro j hj
    obtain ⟨x,hx,h⟩ := H j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    dsimp [φ] at h
    rw [ZMod.natCast_zmod_val] at h
    have eq : a+u+(j:ZMod b)*d=y := by rw [add_right_comm,← h]; abel
    rwa [eq]
  have hb : 0 < b := NeZero.pos b
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have leCard : S.card ≤ b := by simpa using card_le_univ S
  have lim := bounded_recurrence (u:=fun n => weight (words b D n))
    (r:=(D.card:ℝ)/b) (a:=weight D) (B:=(f k).toReal-1)
    ((div_le_one hbr).mpr (by exact_mod_cast cardD.le.trans leCard))
    (fun n => bounded_weight (by omega : 0<k) (words_zero zeroD b n)
       (residue_words_free hk D low modfree n) hfin)
    (fun n => layer hb (words_zero zeroD b n) low)
  have mass : (∑ x ∈ S, 1/((φ x:ℝ)+1)) = weight D + 1 := by
    have part (x : ℕ) : 1/((x:ℝ)+1) = coeff x + (if x=0 then 1 else 0) := by
      by_cases h : x=0 <;> simp [coeff,h]
    rw [← sum_image (f := fun n : ℕ => 1/((n:ℝ)+1)) (g := φ) (s := S) inj.injOn]
    change (∑ x ∈ D, 1/((x:ℝ)+1)) = weight D + 1
    simp [part,weight,Finset.sum_add_distrib,zeroD]
  change _ ≤ (b:ℝ) * (∑ x ∈ S, 1/((φ x:ℝ)+1)) at anchor
  rw [mass] at anchor
  rw [cardD] at lim
  have bound := mul_le_mul_of_nonneg_left lim hbr.le
  field_simp at bound
  nlinarith

/-- Finite logarithmic consequence stated using the board's f and standard representatives. -/
theorem board_cyclic_mass {b k : ℕ} [NeZero b] (S : Finset (ZMod b))
    (hk : 3 ≤ k) (hb : 2 ≤ b) (hne : S.Nonempty) (hfin : f k ≠ ⊤)
    (free : ∀ a d : ZMod b, d ≠ 0 → ¬ ∀ j < k, a+(j:ZMod b)*d ∈ S) :
    ((S.card:ℝ)/b)*Real.log (b:ℝ) - 1 ≤
      (1-(S.card:ℝ)/b)*(f k).toReal := by
  have hf := (cyclic_harmonic_lift (by omega : 2 ≤ k) S hne free).resolve_left hfin
  have hbr : 0 < (b:ℝ) := by positivity
  have hsum : (∑ i : Fin b, 1/((i.val:ℝ)+1)) = (harmonic b:ℝ) := by
    rw [harmonic, Finset.sum_range]
    simp [one_div]
  rw [hsum] at hf
  have hlog : Real.log (b:ℝ) ≤ (harmonic b : ℝ) := by
    apply le_trans _ (log_add_one_le_harmonic b)
    apply Real.log_le_log hbr
    push_cast
    linarith
  have hcard : (S.card:ℝ) ≤ b := by exact_mod_cast (show S.card ≤ b by simpa using card_le_univ S)
  have hlog' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg S.card)
  field_simp
  nlinarith
end Erdos169

end

section

namespace Erdos169

/-- Cast a sparse subset of an integer interval to the circle. The hypothesis
on integer representatives is precisely the conclusion of thin_transfer. -/
theorem residues_of_int_transfer {k N b : ℕ} [NeZero b]
    (hNb : N < b) (S : Finset ℤ) (bounds : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N)
    (free : ∀ (s : ℕ → ℤ) (d : ℤ), 0 < d → d < b → (∀ j < k, s j ∈ S) →
      ¬ ∀ j < k, s j ≡ s 0 + (j : ℤ)*d [ZMOD (b : ℤ)]) :
    ∃ T : Finset (ZMod b), T.card = S.card ∧
      ∀ a d : ZMod b, d ≠ 0 → ¬ ∀ j < k, a + (j : ZMod b)*d ∈ T := by
  classical
  let T := S.image (fun x : ℤ => (x : ZMod b))
  have rep (x : ℤ) (hx : x ∈ S) : ((x : ZMod b).val : ℤ) = x := by
    have hx' := bounds x hx
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨T, Finset.card_image_iff.mpr ?_, ?_⟩
  · intro x hx y hy heq
    simpa only [rep x hx, rep y hy] using congrArg (fun u : ZMod b => (u.val : ℤ)) heq
  · intro a d hd hprog
    let s (j : ℕ) : ℤ := (a + (j : ZMod b)*d).val
    have hsd : 0 < d.val := by
      by_contra! hn
      have hz : d.val = 0 := by omega
      exact hd ((ZMod.val_eq_zero d).mp hz)
    have hmem j (hj : j < k) : s j ∈ S := by
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hprog j hj)
      change ((a + (j : ZMod b)*d).val : ℤ) ∈ S
      rw [← he, rep x hx]
      exact hx
    apply free s d.val (by exact_mod_cast hsd) (by exact_mod_cast d.val_lt) hmem
    intro j _
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp [s]
end Erdos169

end

section

namespace F169.Params

/-- Round the padded interval length up to a radix congruent to one modulo Q!. -/
def radix (N Q : ℕ) : ℕ :=
  ((N + 2*(N/Q + 1))/Q.factorial + 1)*Q.factorial + 1

theorem radix_bounds (N Q : ℕ) :
    N + 2*(N/Q + 1) < radix N Q ∧
    radix N Q ≤ N + 2*(N/Q + 1) + Q.factorial + 1 := by
  let A := N + 2*(N/Q + 1)
  let m := Q.factorial
  have hm : 0 < m := Nat.factorial_pos _
  have hrem : A % m < m := Nat.mod_lt _ hm
  have hrec := Nat.mod_add_div A m
  change A < (A / m + 1)*m + 1 ∧ (A / m + 1)*m + 1 ≤ A + m + 1
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (A / m) m]
  omega

theorem radix_gt (N Q : ℕ) : N < radix N Q := by
  have h := (radix_bounds N Q).1
  omega

theorem radix_gap (N Q : ℕ) (hQ : 0 < Q) :
    (radix N Q : ℤ) < ((radix N Q : ℤ) - N)*((Q : ℤ)+1) := by
  have hpad := (radix_bounds N Q).1
  have hd : N < (N/Q+1)*Q := by
    have h := Nat.mod_add_div N Q
    have hr := Nat.mod_lt N hQ
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N/Q) Q]
    omega
  have hf : N/Q+1 ≤ radix N Q - N := by omega
  have hmul := Nat.mul_le_mul_right Q hf
  have hstrict : N < (radix N Q - N)*Q := lt_of_lt_of_le hd hmul
  have hN := (radix_gt N Q).le
  have hi : (N : ℤ) < ((radix N Q : ℤ) - N)*(Q : ℤ) := by
    have hh : (N : ℤ) < (((radix N Q - N)*Q : ℕ) : ℤ) := by exact_mod_cast hstrict
    simpa only [Nat.cast_mul, Nat.cast_sub hN] using hh
  nlinarith

theorem radix_modEq (N Q q : ℕ) (hq : 0 < q) (hqQ : q ≤ Q) :
    (radix N Q : ℤ) ≡ 1 [ZMOD (q : ℤ)] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  have hqf := Nat.dvd_factorial hq hqQ
  have hdiv : q ∣ ((N + 2*(N/Q+1)) / Q.factorial + 1)*Q.factorial :=
    dvd_mul_of_dvd_right hqf _
  simpa [radix] using (show (q : ℤ) ∣ ((((N + 2*(N/Q+1)) / Q.factorial + 1)*Q.factorial : ℕ) : ℤ) by exact_mod_cast hdiv)

theorem radix_scaled_upper (N Q : ℕ) (hsize : (Q.factorial+3)*Q ≤ N) :
    radix N Q * Q ≤ N*(Q+3) := by
  have h := Nat.mul_le_mul_right Q (radix_bounds N Q).2
  have hd := Nat.div_mul_le_self N Q
  nlinarith

/-- For fixed Q this hypothesis on N is eventually automatic. -/
theorem radix_all (N Q : ℕ) (hQ : 2 ≤ Q) (hsize : (Q.factorial+3)*Q ≤ N) :
    N < radix N Q ∧ radix N Q*Q ≤ N*(Q+3) ∧
    (radix N Q : ℤ) < ((radix N Q : ℤ) - N)*((Q : ℤ)+1) ∧
    ∀ q : ℕ, 1 < q → q ≤ Q → (radix N Q : ℤ) ≡ 1 [ZMOD (q : ℤ)] :=
  ⟨radix_gt N Q, radix_scaled_upper N Q hsize, radix_gap N Q (by omega),
    fun q h h' => radix_modEq N Q q (by omega) h'⟩

end F169.Params

end

section

namespace F169.Params

/-- Direct propagation of cardinalities: retaining a share 1−1/Q of a
majority and padding by a factor at most 1+3/Q costs at most 4/Q in
twice the resulting density. -/
theorem radix_density {N Q a s : ℕ} (hQ : 2 ≤ Q)
    (hsize : (Q.factorial+3)*Q ≤ N) (hmajor : N ≤ 2*a)
    (hkeep : (1-1/(Q:ℝ))*(a:ℝ) ≤ s) :
    (1-4/(Q:ℝ))/2 ≤ (s:ℝ)/(radix N Q : ℝ) := by
  let b := radix N Q
  have hbr : 0 < (b:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (radix_gt N Q))
  have hqr : (0:ℝ) < Q := by exact_mod_cast (show 0<Q by omega)
  have hq1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 1≤Q by omega)
  have hmaj : (N:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hmajor
  have hpad : (b:ℝ)*(Q:ℝ) ≤ (N:ℝ)*((Q:ℝ)+3) := by exact_mod_cast radix_scaled_upper N Q hsize
  have hret : ((Q:ℝ)-1)*(a:ℝ) ≤ (s:ℝ)*Q := by
    have h := mul_le_mul_of_nonneg_right hkeep hqr.le
    field_simp [ne_of_gt hqr] at h
    nlinarith
  have hNb : (N:ℝ) ≤ (b:ℝ) := by exact_mod_cast (radix_gt N Q).le
  have hmaj' := mul_le_mul_of_nonneg_left hmaj (sub_nonneg.mpr hq1)
  have hgoal : ((Q:ℝ)-4)*(b:ℝ) ≤ 2*(s:ℝ)*Q := by nlinarith
  change (1-4/(Q:ℝ))/2 ≤ (s:ℝ)/(b:ℝ)
  apply (le_div_iff₀ hbr).mpr
  field_simp [ne_of_gt hqr]
  nlinarith

end F169.Params

end

section

open OMA.S_erdos_169

namespace Darby169.Majority

private theorem signed_of_positive {A : Finset ℤ} {k : ℕ} (hk : 0 < k)
    (hp : ∀ a e : ℤ, 0 < e → ¬ ∀ i < k, a + (i : ℤ)*e ∈ A) :
    ∀ a e : ℤ, e ≠ 0 → ¬ ∀ i < k, a + (i : ℤ)*e ∈ A := by
  intro a e he h
  rcases lt_or_gt_of_ne he with hneg | hpos
  · apply hp (a+((k-1 : ℕ):ℤ)*e) (-e) (by omega)
    intro i hi
    have ht := h (k-1-i) (by omega)
    have hi' : i ≤ k-1 := by omega
    rw [Nat.cast_sub hi'] at ht
    convert ht using 1
    ring
  · exact hp a e hpos h

/-- A majority color at the critical interval, free of signed integer
progressions even when represented in the decreasing orientation. -/
theorem exists_majority (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : Finset ℤ, (∀ x ∈ A, 1 ≤ x ∧ x ≤ (W k - 1 : ℕ)) ∧
      W k - 1 ≤ 2*A.card ∧
      ∀ a e : ℤ, e ≠ 0 → ¬ ∀ i < k, a+(i:ℤ)*e ∈ A := by
  classical
  by_cases hz : W k = 0
  · refine ⟨∅, by simp, by simp [hz], ?_⟩
    intro a e he h
    simpa using (h 0 (by omega))
  -- Direct form of Coloring.exists_critical, using the board definition of W.
  have critical : ∃ c : ℕ → Bool, ¬ ∃ a d : ℕ, 0 < d ∧
        (∀ i < k, 1 ≤ a+i*d ∧ a+i*d ≤ W k-1) ∧ ∀ i < k, c (a+i*d) = c a := by
    by_contra! bad
    have le : W k ≤ W k - 1 := Nat.sInf_le (s := {N : ℕ | ∀ c : ℕ → Bool,
      ∃ a d : ℕ, 0 < d ∧ (∀ i < k, 1 ≤ a+i*d ∧ a+i*d ≤ N) ∧ ∀ i < k, c (a+i*d) = c a}) bad
    omega
  obtain ⟨c,hc⟩ := critical
  let N := W k - 1
  let I : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let A (b : Bool) := I.filter (fun x => c x.toNat = b)
  have mem (b : Bool) (z : ℤ) :
      z ∈ A b ↔ (1 ≤ z ∧ z ≤ N) ∧ c z.toNat = b := by simp [A, I]
  have dis : Disjoint (A false) (A true) := by
    apply Finset.disjoint_left.mpr
    intro z h g
    have h1 := ((mem false z).mp h).2
    have h2 := ((mem true z).mp g).2
    simp_all
  have full : A false ∪ A true = I := by
    ext z
    simp only [Finset.mem_union, mem, I, Finset.mem_Icc]
    cases c z.toNat <;> simp
  have count : (A false).card + (A true).card = N := by
    rw [← Finset.card_union_of_disjoint dis, full]
    simp [I, Int.card_Icc]
  obtain ⟨b, hcard⟩ : ∃ b : Bool, N ≤ 2*(A b).card := by
    by_cases hb : N ≤ 2*(A false).card
    · exact ⟨false, hb⟩
    · exact ⟨true, by omega⟩
  refine ⟨A b, fun x hx => ((mem b x).mp hx).1, hcard,
    signed_of_positive (by omega) ?_⟩
  intro a e he horb
  have hapt (i : ℕ) (hi : i < k) := (mem b _).mp (horb i hi)
  have h0 := hapt 0 (by omega)
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  have hacast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hecast : (e.toNat : ℤ) = e := Int.toNat_of_nonneg (by omega)
  have hcast (i : ℕ) : ((a.toNat+i*e.toNat : ℕ) : ℤ) = a+(i:ℤ)*e := by
    push_cast
    rw [hacast, hecast]
  apply hc
  refine ⟨a.toNat, e.toNat, by omega, ?_, ?_⟩
  · intro i hi
    have hv := (hapt i hi).1
    change 1 ≤ a.toNat + i*e.toNat ∧ a.toNat+i*e.toNat ≤ N
    have hh := hcast i
    omega
  · intro i hi
    have hz : (a+(i:ℤ)*e).toNat = a.toNat+i*e.toNat := by
      exact (congrArg Int.toNat (hcast i)).symm.trans (Int.toNat_natCast _)
    have h := (hapt i hi).2
    rw [hz] at h
    exact h.trans h0.2.symm


end Darby169.Majority

end

section

open OMA.S_erdos_169 Filter

namespace Erdos169

/-- The leading-digit estimate in real units, with an explicit linear loss. -/
theorem harmonic_of_density {L F r d : ℝ} (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hd : 0 ≤ d) (hr : (1-d)/2 ≤ r)
    (hh : r*L-1 ≤ (1-r)*F) :
    (1-2*d)*L-2 ≤ F := by
  have a := mul_le_mul_of_nonneg_right hr hL
  have b := mul_le_mul_of_nonneg_right hr hF
  have bound : (1-d)*L - 2 ≤ (1+d)*F := by linarith
  apply (le_of_mul_le_mul_left (a := 1+d) _ (by linarith))
  nlinarith [mul_nonneg (sq_nonneg d) hL]


/-- Explicit finite coefficient with fixed approximation parameter Q. -/
theorem unit_finite (k Q : ℕ) (hk : 3 ≤ k) (hQ8 : 8 ≤ Q) (long : Q^(Q+1) < k)
    (large : (Q.factorial+3)*Q ≤ W k - 1) (hfin : f k ≠ ⊤) :
    (1-8/(Q:ℝ))*Real.log (W k:ℝ)-2 ≤ (f k).toReal := by
  classical
  have hQ : 2 ≤ Q := by omega
  let N := W k - 1
  let b := F169.Params.radix N Q
  have kW := Darby169.WFinite.le_board_W (k:=k) (by omega)
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨hNb, scaled, gap, every⟩ := F169.Params.radix_all N Q hQ large
  have hb : 2 ≤ b := by dsimp [b]; omega
  letI : NeZero b := ⟨by omega⟩
  obtain ⟨A, bounds, majority, free⟩ := Darby169.Majority.exists_majority k hk
  obtain ⟨S, hSA, kept, sfree⟩ := fixed_sieve_transfer k Q b N hQ (by omega)
    gap every long A bounds free
  obtain ⟨T, cards, tfree⟩ := residues_of_int_transfer hNb S (fun x hx => bounds x (hSA hx)) sfree
  have qpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have qtwo : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have posb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have dens : (1-4/(Q:ℝ))/2 ≤ (T.card:ℝ)/b := by
    rw [cards]
    exact F169.Params.radix_density hQ large majority kept
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have z : T.card = 0 := by omega
    rw [z] at dens
    have h8 : (8:ℝ) ≤ Q := by exact_mod_cast hQ8
    have : 4/(Q:ℝ) ≤ 1/2 := (div_le_iff₀ qpos).mpr (by linarith)
    norm_num at dens
    linarith
  have raw := board_cyclic_mass T hk hb hT hfin tfree
  have Wb : W k ≤ b := by dsimp [b,N] at hNb ⊢; omega
  have hlog := Real.log_le_log (show (0:ℝ)<W k by exact_mod_cast (by omega : 0<W k))
    (show (W k:ℝ) ≤ b by exact_mod_cast Wb)
  have hm : (T.card:ℝ)/b*Real.log (W k:ℝ)-1 ≤ (1-(T.card:ℝ)/b)*(f k).toReal :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog (by positivity)) 1).trans raw
  have ans := harmonic_of_density
    (Darby169.WFinite.log_W_pos (k:=k) (by omega)).le ENNReal.toReal_nonneg
    (show 0 ≤ 4/(Q:ℝ) by positivity) dens hm
  convert ans using 1 <;> ring

theorem unit_eventual_mass (ε : ℝ) (he : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    (1-ε)*Real.log (W k:ℝ)-2 ≤ (f k).toReal ∨ f k = ⊤ := by
  obtain ⟨t, ht⟩ := exists_nat_gt (8/ε)
  let Q := t+8
  have hQ : 8 ≤ Q := by dsimp [Q]; omega
  have hq : 8/ε ≤ (Q:ℝ) := by dsimp [Q]; push_cast; linarith
  have hqR : (8:ℝ) ≤ Q := by exact_mod_cast hQ
  have hcoef : (1-ε) ≤ (1-8/(Q:ℝ)) := by
    have hh := (div_le_iff₀ he).mp hq
    have hh' : 8/(Q:ℝ) ≤ ε := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  filter_upwards [eventually_ge_atTop (3:ℕ), eventually_gt_atTop (Q^(Q+1)),
    eventually_gt_atTop ((Q.factorial+3)*Q)] with k hk hlong hlarge
  by_cases top : f k = ⊤
  · exact Or.inr top
  · left
    have hw := Darby169.WFinite.le_board_W (k:=k) (by omega)
    have finite := unit_finite k Q hk hQ hlong (by omega) top
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hcoef
      (Darby169.WFinite.log_W_pos (k:=k) (by omega)).le) 2).trans finite


end Erdos169

end

section

/-! Closing inequalities for the residue-sieve lower bound in Erdős Problem 169.
The eventual estimate on the finite construction is an explicit hypothesis.
The board functions W and f are imported unchanged. -/

open OMA.S_erdos_169 Filter

namespace Darby169.UnitLimit

/-- Padding the radix and losing a fraction of one of the two colors. -/
theorem density_of_padding {d N b s : ℝ} (hd : 0 ≤ d)
    (hN : 0 ≤ N) (hb : 0 < b) (hs : 0 ≤ s)
    (hpad : b ≤ (1+d)*N) (hsize : (1-d)*N ≤ 2*s) :
    (1-2*d)/2 ≤ s/b := by
  apply (le_div_iff₀ hb).mpr
  by_cases h : 0 ≤ 1-2*d
  · have hmul := mul_le_mul_of_nonneg_left hpad h
    nlinarith [mul_nonneg (sq_nonneg d) hN]
  · have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hb.le
    linarith

/-- The leading-digit estimate in real units, with an explicit linear loss. -/
theorem harmonic_of_density {L F r d : ℝ} (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hd : 0 ≤ d) (hr : (1-d)/2 ≤ r)
    (hh : r*L-1 ≤ (1-r)*F) :
    (1-2*d)*L-2 ≤ F := by
  have a := mul_le_mul_of_nonneg_right hr hL
  have b := mul_le_mul_of_nonneg_right hr hF
  have bound : (1-d)*L - 2 ≤ (1+d)*F := by linarith
  apply (le_of_mul_le_mul_left (a := 1+d) _ (by linarith))
  nlinarith [mul_nonneg (sq_nonneg d) hL]

theorem log_W_tendsto : Tendsto (fun k : ℕ => Real.log (W k : ℝ)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  apply tendsto_natCast_atTop_atTop.comp
  rw [tendsto_atTop]
  intro n
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with k hn hk
  exact hn.trans (Darby169.WFinite.le_board_W hk)

/-- Additive losses of two units disappear on division by log W. -/
theorem eventually_ratio_of_mass
    (mass : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (1-ε)*Real.log (W k : ℝ)-2 ≤ (f k).toReal ∨ f k = ⊤)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal c ≤ f k / ENNReal.ofReal (Real.log (W k : ℝ)) := by
  let ε := (1-c)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [mass ε hε, log_W_tendsto.eventually_ge_atTop (2/ε),
    eventually_ge_atTop 2] with k h hk h2
  apply Darby169.WFinite.ratio_of_log_mul h2 hc
  by_cases htop : f k = ⊤
  · rw [htop]; exact le_top
  · have h := h.resolve_right htop
    rw [← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    have hu := (div_le_iff₀ hε).mp hk
    dsimp [ε] at h hu
    linarith

/-- A pointwise eventual lower bound for every constant below one gives the unit liminf. -/
theorem unit_liminf_of_eventual
    (h : ∀ c : ℝ, 0 ≤ c → c < 1 → ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal c ≤ f k / ENNReal.ofReal (Real.log (W k : ℝ))) :
    1 ≤ Filter.liminf (fun k : ℕ => f k / ENNReal.ofReal (Real.log (W k : ℝ))) atTop := by
  let x := Filter.liminf (fun k : ℕ => f k / ENNReal.ofReal (Real.log (W k : ℝ))) atTop
  change 1 ≤ x
  by_contra! hx
  have hxfin : x ≠ ⊤ := ne_top_of_lt hx
  have hxreal : x.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hxfin (by simp : (1:ENNReal) ≠ ⊤)).mpr hx
  let c := (x.toReal + 1)/2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c < 1 := by dsimp [c]; linarith
  have hel : ENNReal.ofReal c ≤ x :=
    Filter.le_liminf_of_le (by isBoundedDefault) (h c hc hc')
  have := ENNReal.toReal_mono hxfin hel
  rw [ENNReal.toReal_ofReal hc] at this
  dsimp [c] at this
  linarith


end Darby169.UnitLimit

end

section

open OMA.S_erdos_169 Filter
namespace Erdos169

/-- Unit lower limit in the board's exact variables. -/
theorem unit_liminf :
    1 ≤ Filter.liminf (fun k : ℕ => f k / ENNReal.ofReal (Real.log (W k : ℝ))) atTop :=
  Darby169.UnitLimit.unit_liminf_of_eventual fun _ hc hc' =>
    Darby169.UnitLimit.eventually_ratio_of_mass unit_eventual_mass hc hc'


end Erdos169

end

section

namespace Erdos169
open Finset

private theorem rounded_power {q Q : ℕ} (hq : 1 < q) (hqQ : q ≤ Q) :
    Q^2 ≤ q^(Nat.clog q (Q^2)) ∧ q^(Nat.clog q (Q^2)) ≤ Q^3 := by
  refine ⟨Nat.le_pow_clog hq _, ?_⟩
  have hX : 1 < Q^2 := by nlinarith
  have hpos := Nat.clog_pos hq hX
  have hpred := Nat.pow_pred_clog_lt_self hq hX
  have hrec : (Nat.clog q (Q^2)).pred + 1 = Nat.clog q (Q^2) := Nat.succ_pred_eq_of_pos hpos
  calc
    q ^ Nat.clog q (Q^2) = q ^ (Nat.clog q (Q^2)).pred * q := by
      rw [← pow_succ, hrec]
    _ ≤ Q^2 * Q := Nat.mul_le_mul hpred.le hqQ
    _ = Q^3 := by ring

/-- One omitted residue per candidate denominator. The least power at least Q²
has size at most Q³, so a length-k orbit covers it when k ≥ Q⁴. -/
theorem quartic_sieve_transfer (k Q b N : ℕ) (hQ : 2 ≤ Q) (hb : 0 < b)
    (gap : (b : ℤ) < ((b : ℤ)-N)*((Q : ℤ)+1))
    (baseOne : ∀ q : ℕ, 1 < q → q ≤ Q → (b : ℤ) ≡ 1 [ZMOD (q : ℤ)])
    (long : Q^4 ≤ k)
    (A : Finset ℤ) (bounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (free : ∀ a v : ℤ, v ≠ 0 → ¬ ∀ j < k, a + (j : ℤ)*v ∈ A) :
    ∃ S ⊆ A, (1-1/(Q:ℝ)) * A.card ≤ (S.card : ℝ) ∧
      ∀ (s : ℕ → ℤ) (d : ℤ), 0 < d → d < b → (∀ j < k, s j ∈ S) →
        ¬ ∀ j < k, s j ≡ s 0 + (j : ℤ)*d [ZMOD (b : ℤ)] := by
  classical
  let m (i : Fin (Q-1)) := (i.val+2)^(Nat.clog (i.val+2) (Q^2))
  letI (i : Fin (Q-1)) : NeZero (m i) := ⟨by dsimp [m]; positivity⟩
  let H (i : Fin (Q-1)) : Finset (ZMod (m i)) := {0}
  obtain ⟨t, ht⟩ := sparse_translates (fun i => ZMod (m i)) A H (fun i x => (x : ZMod (m i)))
  let D (i : Fin (Q-1)) : Finset ℤ := A.filter fun (x : ℤ) => (x : ZMod (m i)) + t i ∈ H i
  let bad := univ.biUnion D
  have sub : bad ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  refine ⟨A \ bad, sdiff_subset, ?_, ?_⟩
  · have hbnd : (bad.card : ℚ) ≤ (A.card : ℚ)/Q := calc
      _ ≤ ∑ i : Fin (Q-1), (A.card : ℚ) * (H i).card / Fintype.card (ZMod (m i)) := ht
      _ ≤ ∑ _ : Fin (Q-1), (A.card : ℚ)/(Q^2) := by
        apply sum_le_sum
        intro i _
        simp only [H, card_singleton, Nat.cast_one, mul_one, ZMod.card]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact_mod_cast (rounded_power (q:=i.val+2) (Q:=Q) (by omega) (by omega)).1
      _ ≤ (A.card : ℚ)/Q := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpow : (Q:ℚ)*(↑(Q-1) : ℚ) ≤ (Q:ℚ)^2 := by
          exact_mod_cast (show Q*(Q-1) ≤ Q^2 by simpa [pow_two] using Nat.mul_le_mul_left Q (Nat.sub_le Q 1))
        have hpos : (0:ℚ)<Q := by exact_mod_cast (show 0<Q by omega)
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hpow (show (0:ℚ) ≤ A.card by positivity)]
    have hnat : bad.card * Q ≤ A.card := by
      exact_mod_cast (le_div_iff₀ (show (0:ℚ) < Q by exact_mod_cast (show 0<Q by omega))).mp hbnd
    have hh : (bad.card : ℝ) ≤ (A.card : ℝ)/Q := by
      apply (le_div_iff₀ (by exact_mod_cast (show 0<Q by omega) : (0:ℝ) < Q)).mpr
      exact_mod_cast hnat
    have card := Finset.card_sdiff_add_card_eq_card sub
    have hcard : ((A \ bad).card : ℝ) + (bad.card : ℝ) = A.card := by exact_mod_cast card
    rw [sub_mul,one_mul,one_div,← div_eq_inv_mul]
    linarith
  · intro s d hd hd' incl orbit
    have orig j (hj : j < k) := (Finset.mem_sdiff.mp (incl j hj)).1
    apply F169.Transfer.exclude_with_dirichlet s (by omega) hb ⟨hd,hd'⟩ gap
      (fun j hj => bounds _ (orig j hj)) orbit
    · intro q hq hq'
      let i : Fin (Q-1) := ⟨q-2,by omega⟩
      have hmi : m i = q^(Nat.clog q (Q^2)) := by dsimp [m,i]; rw [Nat.sub_add_cancel (by omega : 2 ≤ q)]
      let e := Nat.clog q (Q^2)
      have hmpos : 0 < q^e := pow_pos (by omega) _
      have hbound := (rounded_power hq hq').2
      have hlt : (q^e-1)*q < k := calc
        (q^e-1)*q < q^e*q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ ≤ Q^3*Q := Nat.mul_le_mul hbound hq'
        _ = Q^4 := by ring
        _ ≤ k := long
      refine ⟨q, e, ZMod.cast (R := ℤ) (-t i), hmpos, dvd_rfl, baseOne q hq hq', hlt, ?_⟩
      intro j hj hmod
      rw [← hmi] at hmod
      have hz := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
      rw [ZMod.intCast_zmod_cast] at hz
      apply (Finset.mem_sdiff.mp (incl j hj)).2
      apply mem_biUnion.mpr
      refine ⟨i, mem_univ i, mem_filter.mpr ⟨orig j hj, ?_⟩⟩
      dsimp [H]; simp [hz]
    · intro e he hall
      apply free (s 0) e he
      intro j hj
      rw [← hall j hj]
      exact orig j hj

end Erdos169

end

section

open OMA.S_erdos_169 Filter
namespace Erdos169

/-- Explicit finite coefficient with fixed approximation parameter Q. -/
theorem quartic_unit_finite (k Q : ℕ) (hk : 3 ≤ k) (hQ8 : 8 ≤ Q) (long : Q^4 ≤ k)
    (large : (Q.factorial+3)*Q ≤ W k - 1) (hfin : f k ≠ ⊤) :
    (1-8/(Q:ℝ))*Real.log (W k:ℝ)-2 ≤ (f k).toReal := by
  classical
  have hQ : 2 ≤ Q := by omega
  let N := W k - 1
  let b := F169.Params.radix N Q
  have kW := Darby169.WFinite.le_board_W (k:=k) (by omega)
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨hNb, scaled, gap, every⟩ := F169.Params.radix_all N Q hQ large
  have hb : 2 ≤ b := by dsimp [b]; omega
  letI : NeZero b := ⟨by omega⟩
  obtain ⟨A, bounds, majority, free⟩ := Darby169.Majority.exists_majority k hk
  obtain ⟨S, hSA, kept, sfree⟩ := quartic_sieve_transfer k Q b N hQ (by omega)
    gap every long A bounds free
  obtain ⟨T, cards, tfree⟩ := residues_of_int_transfer hNb S (fun x hx => bounds x (hSA hx)) sfree
  have qpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have qtwo : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have posb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have dens : (1-4/(Q:ℝ))/2 ≤ (T.card:ℝ)/b := by
    rw [cards]
    exact F169.Params.radix_density hQ large majority kept
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have z : T.card = 0 := by omega
    rw [z] at dens
    have h8 : (8:ℝ) ≤ Q := by exact_mod_cast hQ8
    have : 4/(Q:ℝ) ≤ 1/2 := (div_le_iff₀ qpos).mpr (by linarith)
    norm_num at dens
    linarith
  have raw := board_cyclic_mass T hk hb hT hfin tfree
  have Wb : W k ≤ b := by dsimp [b,N] at hNb ⊢; omega
  have hlog := Real.log_le_log (show (0:ℝ)<W k by exact_mod_cast (by omega : 0<W k))
    (show (W k:ℝ) ≤ b by exact_mod_cast Wb)
  have hm : (T.card:ℝ)/b*Real.log (W k:ℝ)-1 ≤ (1-(T.card:ℝ)/b)*(f k).toReal :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog (by positivity)) 1).trans raw
  have ans := harmonic_of_density
    (Darby169.WFinite.log_W_pos (k:=k) (by omega)).le ENNReal.toReal_nonneg
    (show 0 ≤ 4/(Q:ℝ) by positivity) dens hm
  convert ans using 1 <;> ring


end Erdos169

end

section

open OMA.S_erdos_169
namespace Erdos169

/-- The alphabet of all residues except zero in a prime base has density (p−1)/p
and no nonconstant k-progression once k≥p. -/
theorem prime_digit_mass {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k) (hk : 3 ≤ k)
    (hfin : f k ≠ ⊤) :
    ((p:ℝ)-1)*Real.log (p:ℝ)-(p:ℝ) ≤ (f k).toReal := by
  letI : Fact (p.Prime) := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have hne : S.Nonempty := ⟨1, by simp [S]⟩
  have free : ∀ a d : ZMod p, d ≠ 0 → ¬ ∀ j < k, a+(j:ZMod p)*d ∈ S := by
    intro a d hd hit
    let t : ZMod p := -a/d
    have hmem := hit t.val (lt_of_lt_of_le t.val_lt hpk)
    rw [ZMod.natCast_zmod_val] at hmem
    have hz : a+t*d=0 := by dsimp [t]; field_simp <;> ring
    simpa [hz, S] using hmem
  have h := board_cyclic_mass S hk hp.two_le hne hfin free
  have hc : S.card = p-1 := by simp [S, Finset.card_erase_of_mem, ZMod.card]
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [hc,Nat.cast_sub (show 1 ≤ p from hp.pos),Nat.cast_one] at h
  field_simp at h
  nlinarith

theorem two_le_log_of_ten {q : ℕ} (hq : 10 ≤ q) : (2:ℝ) ≤ Real.log (q:ℝ) := by
  have ha : (1:ℝ) ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hb : (9:ℝ) ≤ q := by exact_mod_cast (by omega : 9 ≤ q)
  have hc := Real.log_le_log (by norm_num : (0:ℝ)<9) hb
  have hw : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- A small-radix fallback independent of the size of the van der Waerden
number. This is often stronger than the claimed asymptotic estimate when
the factorial padding would be large. -/
theorem quartic_prime_fallback {q k : ℕ} (hq : 10 ≤ q) (hk : q^4 ≤ k)
    (hfin : f k ≠ ⊤) : ((q:ℝ)+2)*Real.log (q:ℝ) ≤ (f k).toReal := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*q) (by omega)
  have h8 : 8*q ≤ q^4 := by
    have hh : 8 ≤ q^3 := by
      have h := Nat.pow_le_pow_left (show 2 ≤ q by omega) 3
      norm_num at h
      exact h
    simpa [pow_succ] using Nat.mul_le_mul_right q hh
  have hpk : p ≤ k := le_trans (le_trans (by omega : p ≤ 8*q) h8) hk
  have bound := prime_digit_mass hp hpk (by omega) hfin
  have hqr : (10:ℝ) ≤ q := by exact_mod_cast hq
  have hpr : 4*(q:ℝ) < p := by exact_mod_cast hlo
  have hlog := two_le_log_of_ten hq
  have hlog' := Real.log_le_log (by positivity : (0:ℝ)<q)
       (by linarith : (q:ℝ) ≤ p)
  have compare := mul_le_mul_of_nonneg_left hlog' (show (0:ℝ) ≤ p-1 by linarith)
  have gain := mul_nonneg (show (0:ℝ) ≤ (p:ℝ)-q-3 by linarith)
      (show (0:ℝ) ≤ Real.log (q:ℝ)-2 by linarith)
  nlinarith

theorem factorial_pad_le_power {q : ℕ} (hq : 10 ≤ q) :
    (q.factorial+3)*q+1 ≤ q^(q+2) := by
  have hF := q.factorial_le_pow
  have h2 : 2 ≤ q^q := by
    calc
      2 ≤ q := by omega
      _ = q^1 := by simp
      _ ≤ q^q := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 4 ≤ q^q*(q-1) := by
    calc
      4 = 2*2 := by decide
      _ ≤ q^q*(q-1) := Nat.mul_le_mul h2 (by omega)
  have diff : q - 1 + 1 = q := by omega
  have low : q.factorial + 4 ≤ q^q*q := by
    nlinarith [show q^q*(q-1)+q^q=q^q*q by rw [← Nat.mul_succ]; congr 1]
  have bound := Nat.mul_le_mul_right q low
  rw [pow_succ, pow_succ]
  nlinarith

end Erdos169

end

section

namespace Erdos169
open OMA.S_erdos_169

/-- A bound for every k above the polynomial threshold q⁴. -/
theorem quartic_ratio_threshold {q k : ℕ} (hq : 10 ≤ q) (hk : q^4 ≤ k) :
    ENNReal.ofReal (1-9/(q:ℝ)) ≤ f k / ENNReal.ofReal (Real.log (W k : ℝ)) := by
  have hk3 : 3 ≤ k := by
    have h := Nat.pow_le_pow_left hq 4
    norm_num at h
    omega
  have hqr : (10:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ)<q := by linarith
  have hcoef : 0 ≤ 1-9/(q:ℝ) := sub_nonneg.mpr ((div_le_iff₀ qp).mpr (by linarith))
  apply Darby169.WFinite.ratio_of_log_mul (by omega) hcoef
  by_cases top : f k = ⊤
  · rw [top]; exact le_top
  · rw [← ENNReal.ofReal_toReal top]
    apply ENNReal.ofReal_le_ofReal
    have fallback := quartic_prime_fallback hq hk top
    have hlog := Darby169.WFinite.log_W_pos (k:=k) (by omega)
    have below : (1-9/(q:ℝ))*Real.log (W k:ℝ) ≤ Real.log (W k:ℝ) := by
      have hco : 1-9/(q:ℝ) ≤ 1 := sub_le_self _ (by positivity)
      simpa using mul_le_mul_of_nonneg_right hco hlog.le
    by_cases large : (q.factorial+3)*q ≤ W k - 1
    · by_cases logsize : 2*(q:ℝ) ≤ Real.log (W k:ℝ)
      · have main := quartic_unit_finite k q hk3 (by omega) hk large top
        apply le_trans _ main
        field_simp
        nlinarith
      · have h := mul_le_mul_of_nonneg_left (two_le_log_of_ten hq)
          (show 0 ≤ (q:ℝ)+2 by linarith)
        linarith
    · have hw : W k ≤ q^(q+2) := by
        have := factorial_pad_le_power hq
        omega
      have wpos := Darby169.WFinite.le_board_W (k:=k) (by omega)
      have cmp := Real.log_le_log (show 0<(W k:ℝ) by exact_mod_cast (by omega : 0<W k))
        (show (W k:ℝ) ≤ (q:ℝ)^(q+2) by exact_mod_cast hw)
      rw [Real.log_pow] at cmp
      push_cast at cmp
      exact below.trans (cmp.trans fallback)

end Erdos169

end

section

namespace Erdos169
open OMA.S_erdos_169

/-- Natural logarithms and nonnegative real square roots. -/
theorem fourth_root_ratio {k : ℕ} (hk : 10000 ≤ k) :
    ENNReal.ofReal (1 - 10/Real.sqrt (Real.sqrt (k:ℝ))) ≤
      f k / ENNReal.ofReal (Real.log (W k : ℝ)) := by
  let x := Real.sqrt (k:ℝ)
  let y := Real.sqrt x
  have hkr : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 ≤ x := Real.sqrt_nonneg _
  have yp : 0 ≤ y := Real.sqrt_nonneg _
  have xs : x^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have ys : y^2=x := Real.sq_sqrt xp
  have xbig : 100 ≤ x := by
    by_contra! small
    have h := mul_self_lt_mul_self xp small
    nlinarith
  have ybig : 10 ≤ y := by
    by_contra! small
    have h := mul_self_lt_mul_self yp small
    nlinarith
  let q := ⌊y⌋₊
  have hq : 10 ≤ q := Nat.le_floor (by exact_mod_cast ybig)
  have qbig : (10:ℝ) ≤ q := by exact_mod_cast hq
  have qy : (q:ℝ) ≤ y := Nat.floor_le yp
  have qfour : q^4 ≤ k := by
    have h2 : (q:ℝ)^2 ≤ x := (pow_le_pow_left₀ (by positivity) qy 2).trans ys.le
    have h4 := (pow_le_pow_left₀ (sq_nonneg (q:ℝ)) h2 2).trans xs.le
    rw [← pow_mul] at h4
    exact_mod_cast h4
  have coef : 9/(q:ℝ) ≤ 10/y := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    have yy : y < q+1 := Nat.lt_floor_add_one y
    linarith
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left coef 1)).trans
    (quartic_ratio_threshold hq qfour)

end Erdos169

end

section

namespace Erdos169
open OMA.S_erdos_169

/-- A numerical threshold directly from the q-parametrized bound. -/
theorem ratio_at_least_ninety_percent {k : ℕ} (hk : 65610000 ≤ k) :
    ENNReal.ofReal (9/10:ℝ) ≤ f k / ENNReal.ofReal (Real.log (W k:ℝ)) := by
  have h := quartic_ratio_threshold (q:=90) (k:=k) (by decide) (by norm_num; exact hk)
  norm_num at h ⊢
  exact h

end Erdos169

end

section

/-! A finite counting proof of the hitting-set lemma in the residue sieve for Erdős 169.
No randomness or external certificates are required. -/
namespace Erdos169

theorem finite_hitting_set {α ι : Type*} [Fintype α]
    (I : Finset ι) (E : ι → Finset α) (K h : ℕ)
    (hK : ∀ i ∈ I, K ≤ (E i).card)
    (hsize : I.card * (Fintype.card α - K)^h < (Fintype.card α)^h) :
    ∃ H : Finset α, H.card ≤ h ∧ ∀ i ∈ I, ∃ x ∈ H, x ∈ E i := by
  classical
  let bad (i : ι) : Finset (Fin h → α) := Fintype.piFinset fun _ => (E i)ᶜ
  have hbad : (I.biUnion bad).card ≤ I.card * (Fintype.card α - K)^h := by
    apply Finset.card_biUnion_le_card_mul
    intro i hi
    simp only [bad, Fintype.card_piFinset_const, Finset.card_compl]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (hK i hi) _) _
  have hl : (I.biUnion bad).card < (Finset.univ : Finset (Fin h → α)).card := by
    simpa using lt_of_le_of_lt hbad hsize
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  refine ⟨Finset.univ.image v, ?_, ?_⟩
  · simpa using (Finset.card_image_le (f := v) (s := Finset.univ))
  · intro i hi
    by_contra! hn
    apply hv
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hi, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    exact Finset.mem_compl.mpr (hn _ (Finset.mem_image_of_mem v (Finset.mem_univ j)))

/-- A set of at most h residues hitting every length-K progression of unit step
whenever the indicated exact integer counting inequality holds. -/
theorem cyclic_hitting_set {m K h : ℕ} [NeZero m] (hK : K ≤ m)
    (hsize : m^2 * (m-K)^h < m^h) :
    ∃ H : Finset (ZMod m), H.card ≤ h ∧
      ∀ a d : ZMod m, IsUnit d → ∃ j : Fin K, a + (j.val : ZMod m) * d ∈ H := by
  classical
  let I := (Finset.univ : Finset (ZMod m × ZMod m)).filter (fun t => IsUnit t.2)
  let E (t : ZMod m × ZMod m) := Finset.univ.image
    (fun j : Fin K => t.1 + (j.val : ZMod m) * t.2)
  have hE (t) (ht : t ∈ I) : K ≤ (E t).card := by
    have hd : IsUnit t.2 := (Finset.mem_filter.mp ht).2
    have hinj : Function.Injective (fun j : Fin K => t.1 + (j.val : ZMod m) * t.2) := by
      intro i j hij
      have hh : (i.val : ZMod m) = (j.val : ZMod m) :=
        hd.mul_left_inj.mp (add_left_cancel hij)
      apply Fin.ext
      simpa [ZMod.val_natCast_of_lt (i.isLt.trans_le hK), ZMod.val_natCast_of_lt (j.isLt.trans_le hK)]
        using congrArg ZMod.val hh
    simp [E, Finset.card_image_of_injective _ hinj]
  have hI : I.card ≤ m^2 := by
    simpa [pow_two] using (Finset.card_le_univ I)
  obtain ⟨H, hH, hit⟩ := finite_hitting_set I E K h hE (by
    simpa using lt_of_le_of_lt (Nat.mul_le_mul_right _ hI) hsize)
  refine ⟨H,hH,?_⟩
  intro a d hd
  obtain ⟨z, hz, he⟩ := hit (a,d) (by simpa [I] using hd)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
  exact ⟨j, hj ▸ hz⟩

/-- The logarithmic ceiling in the manuscript implies the strict integer
union bound. This handles K=m as well. -/
theorem logarithmic_budget {m K : ℕ} (hm : 1 < m) (hK0 : 0 < K) (hKm : K ≤ m) :
    let h := ⌈3 * (m:ℝ) * Real.log m / K⌉₊
    m^2 * (m-K)^h < m^h := by
  let h := ⌈3 * (m:ℝ) * Real.log m / K⌉₊
  change m^2 * (m-K)^h < m^h
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK0
  have hkm : (K:ℝ) ≤ m := by exact_mod_cast hKm
  have hh : 3 * (m:ℝ) * Real.log m / K ≤ h := Nat.le_ceil _
  have hexp : (h:ℝ) * ((K:ℝ)/m) ≥ 3*Real.log m := by
    have hh' := (div_le_iff₀ hk).mp hh
    rw [← mul_div_assoc, ge_iff_le, le_div_iff₀ hm0]
    linarith
  have hn : 0 ≤ 1 - (K:ℝ)/m := sub_nonneg.mpr ((div_le_one hm0).mpr hkm)
  have hpow : (1 - (K:ℝ)/m)^h ≤ Real.exp ((h:ℝ)*(-((K:ℝ)/m))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hn (by linarith [Real.add_one_le_exp (-((K:ℝ)/m))]) _
  have hbase : (m:ℝ)^2 = Real.exp (2 * Real.log m) := by
    rw [two_mul,Real.exp_add,Real.exp_log hm0,pow_two]
  have hh' : (m:ℝ)^2 * (1-(K:ℝ)/m)^h < 1 := calc
    _ ≤ (m:ℝ)^2 * Real.exp ((h:ℝ)*(-((K:ℝ)/m))) :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    _ = Real.exp (2 * Real.log m + (h:ℝ)*(-((K:ℝ)/m))) := by rw [hbase,Real.exp_add]
    _ < 1 := Real.exp_lt_one_iff.mpr (by
      rw [mul_neg]; linarith [Real.log_pos hm1])
  have hratio : 1 - (K:ℝ)/m = ((m:ℝ)-K)/m := by field_simp
  rw [hratio, div_pow, ← mul_div_assoc, div_lt_one (pow_pos hm0 _)] at hh'
  exact_mod_cast (show (m:ℝ)^2 * ((m-K : ℕ):ℝ)^h < (m:ℝ)^h by
    simpa [Nat.cast_sub hKm] using hh')

/-- The cyclic hitting lemma with the logarithmic ceiling and no counting hypothesis. -/
theorem logarithmic_cyclic_hitting_set {m K : ℕ} (hm : 1 < m) (hk : 0 < K) (hKm : K ≤ m) :
    ∃ H : Finset (ZMod m), H.card ≤ ⌈3 * (m:ℝ) * Real.log m / K⌉₊ ∧
      ∀ a d : ZMod m, IsUnit d → ∃ j : Fin K, a + (j.val : ZMod m) * d ∈ H := by
  letI : NeZero m := ⟨by omega⟩
  exact cyclic_hitting_set hKm (logarithmic_budget hm hk hKm)

end Erdos169

end

section

namespace Erdos169
open Finset

/-- Finite sieve transfer. The input is an ordinary progression-free set A on
[1,N], prime powers covering the candidate denominators, and explicit interval
and length inequalities. The theorem constructs a cyclically progression-free
subset and bounds its cardinal loss. Costs are evaluated in Q. -/
theorem thin_transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p e : ι → ℕ) (k Q b N K : ℕ)
    (hm : ∀ i, 1 < p i ^ e i) (hK : 0 < K) (hKm : ∀ i, K ≤ p i ^ e i)
    (hQ : 0 < Q) (hb : 0 < b)
    (gap : (b : ℤ) < ((b : ℤ)-N)*((Q : ℤ)+1))
    (length : (K-1)*Q < k)
    (cover : ∀ q : ℕ, 1 < q → q ≤ Q → ∃ i, p i ∣ q ∧ (b : ℤ) ≡ 1 [ZMOD (p i : ℤ)])
    (A : Finset ℤ) (bounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (free : ∀ a v : ℤ, v ≠ 0 → ¬ ∀ j < k, a + (j : ℤ)*v ∈ A) :
    ∃ S ⊆ A,
      ((A \ S).card : ℚ) ≤ ∑ i,
        (A.card : ℚ)*⌈3 * (p i ^ e i : ℕ) * Real.log (p i ^ e i : ℕ) / K⌉₊ / (p i ^ e i : ℕ) ∧
      ∀ (s : ℕ → ℤ) (d : ℤ), 0 < d → d < b → (∀ j < k, s j ∈ S) →
        ¬ ∀ j < k, s j ≡ s 0 + (j : ℤ)*d [ZMOD (b : ℤ)] := by
  classical
  let m (i : ι) := p i ^ e i
  letI (i : ι) : NeZero (m i) := ⟨by have := hm i; dsimp [m]; omega⟩
  choose H size hit using fun i => logarithmic_cyclic_hitting_set (hm i) hK (hKm i)
  obtain ⟨t, loss⟩ := sparse_translates (fun i => ZMod (m i)) A H
    (fun i x => (x : ZMod (m i)))
  let D (i : ι) : Finset ℤ := A.filter fun (x : ℤ) => (x : ZMod (m i)) + t i ∈ H i
  let bad := univ.biUnion D
  refine ⟨A \ bad, sdiff_subset, ?_, ?_⟩
  · have hdel : A \ (A \ bad) ⊆ bad := by
      intro x hx
      by_contra hn
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hn⟩)
    calc
      _ ≤ (bad.card : ℚ) := by exact_mod_cast card_le_card hdel
      _ ≤ _ := loss.trans (Finset.sum_le_sum (fun i _ => by
        rw [ZMod.card]
        apply div_le_div_of_nonneg_right _ (by positivity)
        gcongr
        exact_mod_cast size i))
  · intro s d hd hd' incl orbit
    have orig j (hj : j < k) := (Finset.mem_sdiff.mp (incl j hj)).1
    have range : ∀ j < k, 1 ≤ s j ∧ s j ≤ N := fun j hj => bounds _ (orig j hj)
    obtain ⟨a,q,hq,hqQ,red,err⟩ := Sieve.exists_reduced_step hb hQ d
    have positive : (0 : ℤ) < (Q : ℤ)+1 := by positivity
    have small := (mul_lt_mul_iff_left₀ positive).mp (lt_of_le_of_lt err gap)
    have one : q = 1 := by
      by_contra hn
      obtain ⟨i, hpq, hb1⟩ := cover q (by omega) hqQ
      let v := (q : ℤ)*d-a*(b : ℤ)
      have cop := Sieve.reduced_step_coprime_power (d := d) (e i) red hpq hb1
      have unit : IsUnit (v : ZMod (m i)) := (ZMod.coe_int_isUnit_iff_isCoprime v _).mpr cop.symm
      obtain ⟨j,hj⟩ := hit i ((s 0 : ZMod (m i))+t i) (v : ZMod (m i)) unit
      have long : (K-1)*q < k := lt_of_le_of_lt (Nat.mul_le_mul_left _ hqQ) length
      have jle : j.val ≤ K-1 := by omega
      have jk := lt_of_le_of_lt (Nat.mul_le_mul_right q jle) long
      apply (Finset.mem_sdiff.mp (incl _ jk)).2
      apply Finset.mem_biUnion.mpr
      refine ⟨i, mem_univ i, Finset.mem_filter.mpr ⟨orig _ jk, ?_⟩⟩
      rw [F169.Transfer.unwrap_stride s long small range orbit j.val jle]
      push_cast
      dsimp [v] at hj
      push_cast at hj
      convert! hj using 1 <;> ring
    subst q
    have vn : d-a*b ≠ 0 := by
      intro hz
      by_cases ha : a ≤ 0
      · have := mul_nonpos_of_nonpos_of_nonneg ha (by exact_mod_cast hb.le : (0:ℤ) ≤ b)
        omega
      · have := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (by exact_mod_cast hb.le : (0:ℤ) ≤ b)
        simp only [one_mul] at this
        omega
    apply free (s 0) (d-a*b) vn
    intro j hj
    have hform := F169.Transfer.unwrap_stride (t := j) s (by simpa using hj) small range orbit j le_rfl
    have eq : s j = s 0 + (j:ℤ)*(d-a*b) := by simpa using hform
    rw [← eq]
    exact orig j hj

end Erdos169

end

section

namespace Erdos169
open Finset

/-- Chebyshev's explicit two-term inequality simplified for the sieve range. -/
theorem cubic_primeCounting {Q : ℕ} (hQ : 100 ≤ Q) :
    (Q.primeCounting : ℝ) ≤ 5 * Q / Real.log Q := by
  have hx : 1 < (Q : ℝ) := by exact_mod_cast (show 1 < Q by omega)
  have hpos : 0 < (Q : ℝ) := by linarith
  have hlog := Real.log_pos hx
  have hroot := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  have h4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hrootlog : Real.sqrt (Q : ℝ) * Real.log Q ≤ 2 * Q := by
    have l := Real.log_le_sub_one_of_pos hroot
    rw [Real.log_sqrt hpos.le] at l
    nlinarith [mul_le_mul_of_nonneg_left l hroot.le]
  have h := Chebyshev.pi_le_log4_mul_div hx
  rw [Nat.floor_natCast, Real.log_sqrt hpos.le] at h
  apply (le_div_iff₀ hlog).2
  calc
    (Q.primeCounting : ℝ) * Real.log Q ≤
        (Real.log 4 * Q / (Real.log Q / 2) + Real.sqrt Q) * Real.log Q :=
      mul_le_mul_of_nonneg_right h hlog.le
    _ = (2 * Real.log 4) * Q + Real.sqrt Q * Real.log Q := by
      field_simp
    _ ≤ 5 * Q := by nlinarith [mul_le_mul_of_nonneg_right h4 hpos.le]

/-- Rounding a hitting-set cardinality contributes at most one residue per prime. -/
theorem cubic_single_cost {Q m h : ℕ} (hQ : 100 ≤ Q)
    (hm : Q^2 ≤ m ∧ m ≤ Q^3)
    (hh : h ≤ ⌈3 * (m : ℝ) * Real.log m / (Q : ℝ)^2⌉₊) :
    (h : ℝ) / m ≤ (9 * Real.log Q + 1) / (Q : ℝ)^2 := by
  have hpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hmL : (Q : ℝ)^2 ≤ m := by exact_mod_cast hm.1
  have hmU : (m : ℝ) ≤ (Q : ℝ)^3 := by exact_mod_cast hm.2
  have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le (sq_pos_of_pos hpos) hmL
  have hmNat : 0 < m := by exact_mod_cast hmpos
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hlog : Real.log m ≤ 3 * Real.log Q := by
    simpa using (Real.log_le_log hmpos hmU)
  have ha : 0 ≤ 3 * (m : ℝ) * Real.log m / (Q : ℝ)^2 := by
    have := Real.log_nonneg hm1
    positivity
  have hceil := Nat.ceil_lt_add_one ha
  have hcast : (h : ℝ) ≤ (⌈3 * (m : ℝ) * Real.log m / (Q : ℝ)^2⌉₊ : ℕ) := by exact_mod_cast hh
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
  rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]
  have hstep := mul_le_mul_of_nonneg_right (hcast.trans hceil.le) (sq_nonneg (Q : ℝ))
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hpos)), one_mul] at hstep
  nlinarith [mul_le_mul_of_nonneg_left hlog hmpos.le]

/-- Total deletion budget, with an arbitrary finite indexing type injecting into the primes. -/
theorem cubic_sieve_cost_of_card {Q : ℕ} {ι : Type*} [Fintype ι] (hQ : 100 ≤ Q)
    (hcard : Fintype.card ι ≤ Q.primeCounting) (m h : ι → ℕ)
    (hm : ∀ i, Q^2 ≤ m i ∧ m i ≤ Q^3)
    (hh : ∀ i, h i ≤ ⌈3 * (m i : ℝ) * Real.log (m i) / (Q : ℝ)^2⌉₊) (a : ℕ) :
    (∑ i, (a : ℝ) * h i / m i) ≤ 50 * a / Q := by
  have hpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have h3 : (3:ℝ) ≤ Q := by exact_mod_cast (show 3 ≤ Q by omega)
  have hlog1 : 1 ≤ Real.log Q := by
    apply (Real.le_log_iff_exp_le hpos).2
    linarith [Real.exp_one_lt_three]
  have hlog : 0 < Real.log Q := by linarith
  have hc : (Fintype.card ι : ℝ) ≤ 5 * Q / Real.log Q :=
    (show (Fintype.card ι : ℝ) ≤ Q.primeCounting by exact_mod_cast hcard).trans (cubic_primeCounting hQ)
  have hbound : 0 ≤ (9 * Real.log Q + 1) / (Q : ℝ)^2 := by positivity
  have ha : 0 ≤ (a : ℝ) := by positivity
  calc
    _ ≤ ∑ _ : ι, (a : ℝ) * ((9 * Real.log Q + 1) / (Q : ℝ)^2) := by
      apply sum_le_sum
      intro i _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (cubic_single_cost hQ (hm i) (hh i)) ha
    _ = Fintype.card ι * ((a : ℝ) * ((9 * Real.log Q + 1) / (Q : ℝ)^2)) := by simp
    _ ≤ (5 * Q / Real.log Q) * ((a : ℝ) * ((9 * Real.log Q + 1) / (Q : ℝ)^2)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg ha hbound)
    _ ≤ 50 * a / Q := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hlog1 (mul_nonneg hpos.le ha)]

theorem cubic_sieve_cost {Q : ℕ} (hQ : 100 ≤ Q) (m h : Nat.primesLE Q → ℕ)
    (hm : ∀ i, Q^2 ≤ m i ∧ m i ≤ Q^3)
    (hh : ∀ i, h i ≤ ⌈3 * (m i : ℝ) * Real.log (m i) / (Q : ℝ)^2⌉₊) (a : ℕ) :
    (∑ i, (a : ℝ) * h i / m i) ≤ 50 * a / Q := by
  apply cubic_sieve_cost_of_card hQ _ m h hm hh a
  simp [Nat.primesLE_card_eq_primeCounting]

end Erdos169

end

section

namespace Erdos169
open Finset

/-- At cubic length, small prime powers cover every denominator. -/
theorem cubic_transfer_of_cost (k Q b N : ℕ) (hQ : 100 ≤ Q) (hb : 0 < b)
    (cost : ∀ (m h : (Nat.primesLE Q) → ℕ),
      (∀ i, Q^2 ≤ m i ∧ m i ≤ Q^3) →
      (∀ i, h i ≤ ⌈3 * (m i : ℝ) * Real.log (m i) / (Q : ℝ)^2⌉₊) →
      ∀ a : ℕ, (∑ i, (a : ℝ) * h i / m i) ≤ 50 * a / Q)
    (gap : (b : ℤ) < ((b : ℤ)-N)*((Q : ℤ)+1))
    (baseOne : ∀ q : ℕ, 1 < q → q ≤ Q → (b : ℤ) ≡ 1 [ZMOD (q : ℤ)])
    (long : Q^3 ≤ k)
    (A : Finset ℤ) (bounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (free : ∀ a v : ℤ, v ≠ 0 → ¬ ∀ j < k, a + (j : ℤ)*v ∈ A) :
    ∃ S ⊆ A, (1-50/(Q:ℝ)) * A.card ≤ (S.card : ℝ) ∧
      ∀ (s : ℕ → ℤ) (d : ℤ), 0 < d → d < b → (∀ j < k, s j ∈ S) →
        ¬ ∀ j < k, s j ≡ s 0 + (j : ℤ)*d [ZMOD (b : ℤ)] := by
  classical
  let p (i : Nat.primesLE Q) : ℕ := i
  let e (i : Nat.primesLE Q) := Nat.clog (p i) (Q^2)
  let m (i : Nat.primesLE Q) := p i ^ e i
  let h (i : Nat.primesLE Q) := ⌈3 * (m i : ℝ) * Real.log (m i) / (Q : ℝ)^2⌉₊
  have limits (i : Nat.primesLE Q) : Q^2 ≤ m i ∧ m i ≤ Q^3 :=
    rounded_power (Nat.one_lt_of_mem_primesLE i.property) (Nat.le_of_mem_primesLE i.property)
  have hQpos : 0 < Q := by omega
  have hQsq : 0 < Q^2 := by positivity
  have hk : (Q^2 - 1)*Q < k := calc
    _ < Q^2 * Q := Nat.mul_lt_mul_of_pos_right (by omega) hQpos
    _ = Q^3 := by ring
    _ ≤ k := long
  have cov : ∀ q : ℕ, 1 < q → q ≤ Q → ∃ i, p i ∣ q ∧ (b : ℤ) ≡ 1 [ZMOD (p i : ℤ)] := by
    intro q hq hqQ
    have pp := Nat.minFac_prime (show q ≠ 1 by omega)
    have pq := (Nat.minFac_le (show 0 < q by omega)).trans hqQ
    exact ⟨⟨q.minFac, Nat.mem_primesLE.mpr ⟨pq, pp⟩⟩, Nat.minFac_dvd q, baseOne _ pp.one_lt pq⟩
  obtain ⟨S, sub, lost, avoid⟩ := thin_transfer p e k Q b N (Q^2)
    (fun i => lt_of_lt_of_le (by nlinarith : 1 < Q^2) (limits i).1)
    (by positivity) (fun i => (limits i).1) hQpos hb gap hk cov A bounds free
  refine ⟨S,sub,?_,avoid⟩
  have hrat : ((A \ S).card : ℚ) ≤ ∑ i, (A.card : ℚ) * h i / m i := by
    simpa [h,m,Nat.cast_pow] using lost
  have hreal : ((A \ S).card : ℝ) ≤ ∑ i, (A.card : ℝ) * h i / m i := by
    have ht := (Rat.cast_le (K:=ℝ)).2 hrat
    push_cast at ht
    exact ht
  have hlost := hreal.trans (cost m h limits (fun _ => le_rfl) A.card)
  have hcard : ((A \ S).card : ℝ) + (S.card : ℝ) = A.card :=
    by exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  rw [sub_mul, one_mul]
  convert sub_le_iff_le_add.mpr (show (A.card:ℝ) ≤ S.card + 50 * A.card / Q by linarith) using 1
  ring

end Erdos169

end

section

namespace Erdos169
open Finset

/-- A prime-power logarithmic hitting sieve leaves share at least 1−50/Q
of every progression-free input at length k ≥ Q³. -/
theorem cubic_sieve_transfer (k Q b N : ℕ) (hQ : 100 ≤ Q) (hb : 0 < b)
    (gap : (b : ℤ) < ((b : ℤ)-N)*((Q : ℤ)+1))
    (baseOne : ∀ q : ℕ, 1 < q → q ≤ Q → (b : ℤ) ≡ 1 [ZMOD (q : ℤ)])
    (long : Q^3 ≤ k)
    (A : Finset ℤ) (bounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (free : ∀ a v : ℤ, v ≠ 0 → ¬ ∀ j < k, a + (j : ℤ)*v ∈ A) :
    ∃ S ⊆ A, (1-50/(Q:ℝ)) * A.card ≤ (S.card : ℝ) ∧
      ∀ (s : ℕ → ℤ) (d : ℤ), 0 < d → d < b → (∀ j < k, s j ∈ S) →
        ¬ ∀ j < k, s j ≡ s 0 + (j : ℤ)*d [ZMOD (b : ℤ)] := by
  exact cubic_transfer_of_cost k Q b N hQ hb (cubic_sieve_cost hQ) gap baseOne long A bounds free

end Erdos169

end

section

open OMA.S_erdos_169
namespace Erdos169.Cubic

/-- The alphabet of all residues except zero in a prime base has density (p−1)/p
and no nonconstant k-progression once k≥p. -/
theorem prime_digit_mass {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k) (hk : 3 ≤ k)
    (hfin : f k ≠ ⊤) :
    ((p:ℝ)-1)*Real.log (p:ℝ)-(p:ℝ) ≤ (f k).toReal := by
  letI : Fact (p.Prime) := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have hne : S.Nonempty := ⟨1, by simp [S]⟩
  have free : ∀ a d : ZMod p, d ≠ 0 → ¬ ∀ j < k, a+(j:ZMod p)*d ∈ S := by
    intro a d hd hit
    let t : ZMod p := -a/d
    have hmem := hit t.val (lt_of_lt_of_le t.val_lt hpk)
    rw [ZMod.natCast_zmod_val] at hmem
    have hz : a+t*d=0 := by dsimp [t]; field_simp <;> ring
    simpa [hz, S] using hmem
  have h := board_cyclic_mass S hk hp.two_le hne hfin free
  have hc : S.card = p-1 := by simp [S, Finset.card_erase_of_mem, ZMod.card]
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [hc,Nat.cast_sub (show 1 ≤ p from hp.pos),Nat.cast_one] at h
  field_simp at h
  nlinarith

theorem two_le_log_of_ten {q : ℕ} (hq : 10 ≤ q) : (2:ℝ) ≤ Real.log (q:ℝ) := by
  have ha : (1:ℝ) ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hb : (9:ℝ) ≤ q := by exact_mod_cast (by omega : 9 ≤ q)
  have hc := Real.log_le_log (by norm_num : (0:ℝ)<9) hb
  have hw : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- A small-radix fallback independent of the size of the van der Waerden
number. This is often stronger than the claimed asymptotic estimate when
the factorial padding would be large. -/
theorem prime_fallback {q k : ℕ} (hq : 10 ≤ q) (hk : q^3 ≤ k)
    (hfin : f k ≠ ⊤) : ((q:ℝ)+2)*Real.log (q:ℝ) ≤ (f k).toReal := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*q) (by omega)
  have h8 : 8*q ≤ q^3 := by
    have hh : 8 ≤ q^2 := by
      have h := Nat.pow_le_pow_left (show 3 ≤ q by omega) 2
      norm_num at h
      omega
    simpa [pow_succ] using Nat.mul_le_mul_right q hh
  have hpk : p ≤ k := le_trans (le_trans (by omega : p ≤ 8*q) h8) hk
  have bound := prime_digit_mass hp hpk (by omega) hfin
  have hqr : (10:ℝ) ≤ q := by exact_mod_cast hq
  have hpr : 4*(q:ℝ) < p := by exact_mod_cast hlo
  have hlog := two_le_log_of_ten hq
  have hlog' := Real.log_le_log (by positivity : (0:ℝ)<q)
       (by linarith : (q:ℝ) ≤ p)
  have compare := mul_le_mul_of_nonneg_left hlog' (show (0:ℝ) ≤ p-1 by linarith)
  have gain := mul_nonneg (show (0:ℝ) ≤ (p:ℝ)-q-3 by linarith)
      (show (0:ℝ) ≤ Real.log (q:ℝ)-2 by linarith)
  nlinarith

theorem factorial_pad_le_power {q : ℕ} (hq : 10 ≤ q) :
    (q.factorial+3)*q+1 ≤ q^(q+2) := by
  have hF := q.factorial_le_pow
  have h2 : 2 ≤ q^q := by
    calc
      2 ≤ q := by omega
      _ = q^1 := by simp
      _ ≤ q^q := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 4 ≤ q^q*(q-1) := by
    calc
      4 = 2*2 := by decide
      _ ≤ q^q*(q-1) := Nat.mul_le_mul h2 (by omega)
  have diff : q - 1 + 1 = q := by omega
  have low : q.factorial + 4 ≤ q^q*q := by
    nlinarith [show q^q*(q-1)+q^q=q^q*q by rw [← Nat.mul_succ]; congr 1]
  have bound := Nat.mul_le_mul_right q low
  rw [pow_succ, pow_succ]
  nlinarith

end Erdos169.Cubic

end

section

namespace F169.Params

/-- Direct propagation of cardinalities: retaining a share 1−50/Q of a
majority and padding by a factor at most 1+3/Q costs at most 53/Q in
twice the resulting density. -/
theorem cubic_radix_density {N Q a s : ℕ} (hQ : 50 ≤ Q)
    (hsize : (Q.factorial+3)*Q ≤ N) (hmajor : N ≤ 2*a)
    (hkeep : (1-50/(Q:ℝ))*(a:ℝ) ≤ s) :
    (1-53/(Q:ℝ))/2 ≤ (s:ℝ)/(radix N Q : ℝ) := by
  let b := radix N Q
  have hbr : 0 < (b:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (radix_gt N Q))
  have hqr : (0:ℝ) < Q := by exact_mod_cast (show 0<Q by omega)
  have hq1 : (50:ℝ) ≤ Q := by exact_mod_cast (show 50≤Q by omega)
  have hmaj : (N:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hmajor
  have hpad : (b:ℝ)*(Q:ℝ) ≤ (N:ℝ)*((Q:ℝ)+3) := by exact_mod_cast radix_scaled_upper N Q hsize
  have hret : ((Q:ℝ)-50)*(a:ℝ) ≤ (s:ℝ)*Q := by
    have h := mul_le_mul_of_nonneg_right hkeep hqr.le
    field_simp [ne_of_gt hqr] at h
    nlinarith
  have hNb : (N:ℝ) ≤ (b:ℝ) := by exact_mod_cast (radix_gt N Q).le
  have hmaj' := mul_le_mul_of_nonneg_left hmaj (sub_nonneg.mpr hq1)
  have hgoal : ((Q:ℝ)-53)*(b:ℝ) ≤ 2*(s:ℝ)*Q := by nlinarith
  change (1-53/(Q:ℝ))/2 ≤ (s:ℝ)/(b:ℝ)
  apply (le_div_iff₀ hbr).mpr
  field_simp [ne_of_gt hqr]
  nlinarith

end F169.Params

end

section

open OMA.S_erdos_169 Filter
namespace Erdos169

/-- Explicit finite coefficient with fixed approximation parameter Q. -/
theorem cubic_unit_finite (k Q : ℕ) (hk : 3 ≤ k) (hQ120 : 120 ≤ Q) (long : Q^3 ≤ k)
    (large : (Q.factorial+3)*Q ≤ W k - 1) (hfin : f k ≠ ⊤) :
    (1-106/(Q:ℝ))*Real.log (W k:ℝ)-2 ≤ (f k).toReal := by
  classical
  have hQ : 2 ≤ Q := by omega
  let N := W k - 1
  let b := F169.Params.radix N Q
  have kW := Darby169.WFinite.le_board_W (k:=k) (by omega)
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨hNb, scaled, gap, every⟩ := F169.Params.radix_all N Q hQ large
  have hb : 2 ≤ b := by dsimp [b]; omega
  letI : NeZero b := ⟨by omega⟩
  obtain ⟨A, bounds, majority, free⟩ := Darby169.Majority.exists_majority k hk
  obtain ⟨S, hSA, kept, sfree⟩ := cubic_sieve_transfer k Q b N (by omega) (by omega)
    gap every long A bounds free
  obtain ⟨T, cards, tfree⟩ := residues_of_int_transfer hNb S (fun x hx => bounds x (hSA hx)) sfree
  have qpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have qtwo : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have posb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have dens : (1-53/(Q:ℝ))/2 ≤ (T.card:ℝ)/b := by
    rw [cards]
    exact F169.Params.cubic_radix_density (by omega) large majority kept
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have z : T.card = 0 := by omega
    rw [z] at dens
    have h120 : (120:ℝ) ≤ Q := by exact_mod_cast hQ120
    have : 53/(Q:ℝ) ≤ 1/2 := (div_le_iff₀ qpos).mpr (by linarith)
    norm_num at dens
    linarith
  have raw := board_cyclic_mass T hk hb hT hfin tfree
  have Wb : W k ≤ b := by dsimp [b,N] at hNb ⊢; omega
  have hlog := Real.log_le_log (show (0:ℝ)<W k by exact_mod_cast (by omega : 0<W k))
    (show (W k:ℝ) ≤ b by exact_mod_cast Wb)
  have hm : (T.card:ℝ)/b*Real.log (W k:ℝ)-1 ≤ (1-(T.card:ℝ)/b)*(f k).toReal :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog (by positivity)) 1).trans raw
  have ans := harmonic_of_density
    (Darby169.WFinite.log_W_pos (k:=k) (by omega)).le ENNReal.toReal_nonneg
    (show 0 ≤ 53/(Q:ℝ) by positivity) dens hm
  convert ans using 1 <;> ring


end Erdos169

end

section

namespace Erdos169
open OMA.S_erdos_169

/-- A bound for every k above the polynomial threshold q³. -/
theorem cubic_ratio_threshold {q k : ℕ} (hq : 120 ≤ q) (hk : q^3 ≤ k) :
    ENNReal.ofReal (1-107/(q:ℝ)) ≤ f k / ENNReal.ofReal (Real.log (W k : ℝ)) := by
  have hk3 : 3 ≤ k := by
    have h := Nat.pow_le_pow_left hq 3
    norm_num at h
    omega
  have hqr : (120:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ)<q := by linarith
  have hcoef : 0 ≤ 1-107/(q:ℝ) := sub_nonneg.mpr ((div_le_iff₀ qp).mpr (by linarith))
  apply Darby169.WFinite.ratio_of_log_mul (by omega) hcoef
  by_cases top : f k = ⊤
  · rw [top]; exact le_top
  · rw [← ENNReal.ofReal_toReal top]
    apply ENNReal.ofReal_le_ofReal
    have fallback := Cubic.prime_fallback (by omega : 10 ≤ q) hk top
    have hlog := Darby169.WFinite.log_W_pos (k:=k) (by omega)
    have below : (1-107/(q:ℝ))*Real.log (W k:ℝ) ≤ Real.log (W k:ℝ) := by
      have hco : 1-107/(q:ℝ) ≤ 1 := sub_le_self _ (by positivity)
      simpa using mul_le_mul_of_nonneg_right hco hlog.le
    by_cases large : (q.factorial+3)*q ≤ W k - 1
    · by_cases logsize : 2*(q:ℝ) ≤ Real.log (W k:ℝ)
      · have main := cubic_unit_finite k q hk3 (by omega) hk large top
        apply le_trans _ main
        field_simp
        nlinarith
      · have h := mul_le_mul_of_nonneg_left (Cubic.two_le_log_of_ten (by omega : 10 ≤ q))
          (show 0 ≤ (q:ℝ)+2 by linarith)
        linarith
    · have hw : W k ≤ q^(q+2) := by
        have := Cubic.factorial_pad_le_power (by omega : 10 ≤ q)
        omega
      have wpos := Darby169.WFinite.le_board_W (k:=k) (by omega)
      have cmp := Real.log_le_log (show 0<(W k:ℝ) by exact_mod_cast (by omega : 0<W k))
        (show (W k:ℝ) ≤ (q:ℝ)^(q+2) by exact_mod_cast hw)
      rw [Real.log_pow] at cmp
      push_cast at cmp
      exact below.trans (cmp.trans fallback)

end Erdos169

end

section

namespace Erdos169
open OMA.S_erdos_169

/-- An effective lower estimate with error at most 108 divided by the real cube root of k. -/
theorem cube_root_ratio {k : ℕ} (hk : 1728000 ≤ k) :
    ENNReal.ofReal (1 - 108/(k:ℝ)^((3:ℝ)⁻¹)) ≤
      f k / ENNReal.ofReal (Real.log (W k : ℝ)) := by
  let y := (k:ℝ)^((3:ℝ)⁻¹)
  have yp : 0 ≤ y := Real.rpow_nonneg (by positivity) _
  have ys : y^3=(k:ℝ) := Real.rpow_inv_natCast_pow (n:=3) (by positivity) (by decide)
  have ybig : 120 ≤ y := by
    have hkr : (120:ℝ)^3 ≤ k := by exact_mod_cast hk
    by_contra! small
    have h := pow_lt_pow_left₀ small yp (by decide : (3:ℕ) ≠ 0)
    linarith
  let q := ⌊y⌋₊
  have hq : 120 ≤ q := Nat.le_floor (by exact_mod_cast ybig)
  have qbig : (120:ℝ) ≤ q := by exact_mod_cast hq
  have qy : (q:ℝ) ≤ y := Nat.floor_le yp
  have qcube : q^3 ≤ k := by
    have h := (pow_le_pow_left₀ (by positivity) qy 3).trans ys.le
    exact_mod_cast h
  have coef : 107/(q:ℝ) ≤ 108/y := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    have yy : y < q+1 := Nat.lt_floor_add_one y
    linarith
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left coef 1)).trans
    (cubic_ratio_threshold hq qcube)

end Erdos169

end

#print axioms Erdos169.unit_liminf
#print axioms Erdos169.quartic_ratio_threshold
#print axioms Erdos169.fourth_root_ratio
#print axioms Erdos169.ratio_at_least_ninety_percent
#print axioms Erdos169.cubic_ratio_threshold
#print axioms Erdos169.cube_root_ratio
