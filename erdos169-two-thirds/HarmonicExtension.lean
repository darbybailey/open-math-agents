import Erdos169TwoThirds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Finite harmonic strengthening for Erdős Problem 169

This extension retains the harmonic number in the critical-coloring proof.
The digit construction uses Alexander Walker's carry-free criterion and
shift, as in arXiv:2203.06045. The sharpening to a logarithmic offset uses
mathlib's bounds on the Euler--Mascheroni lower sequence.
-/

namespace F169
open OMA.S_erdos_169
open scoped BigOperators

private theorem sum_partition (k N : ℕ) (hk : 3 ≤ k) (hN : k ≤ N)
    (c : ℕ → Bool)
    (hc : ¬ ∃ a d : ℕ, 0 < d ∧ (∀ i < k, 1 ≤ a+i*d ∧ a+i*d ≤ N) ∧
              ∀ i < k, c (a+i*d) = c a)
    (F : ℝ)
    (amp : ∀ (C : Finset ℕ) (hC : C.Nonempty),
          C ⊆ Finset.Icc 1 N → ¬ HasAP (C : Set ℕ) k →
          ∑ n ∈ C, (1 : ℝ)/(n:ℝ) ≤
            (1 - (C.card : ℝ)/(2*(N:ℝ)))*(F-1) + 1/(C.min' hC : ℝ)) :
    (2/3:ℝ) * (harmonic N : ℝ) ≤ F := by
  classical
  let I := Finset.Icc 1 N
  let A := I.filter (fun n => c n = c 1)
  let B := I.filter (fun n => c n ≠ c 1)
  have memA {n : ℕ} : n ∈ A ↔ (1 ≤ n ∧ n ≤ N) ∧ c n = c 1 := by simp [A,I]
  have memB {n : ℕ} : n ∈ B ↔ (1 ≤ n ∧ n ≤ N) ∧ c n ≠ c 1 := by simp [B,I]
  have A1 : 1 ∈ A := memA.mpr ⟨⟨by omega, by omega⟩,rfl⟩
  have ha : A.Nonempty := ⟨1,A1⟩
  have hb : B.Nonempty := by
    by_contra h
    apply hc
    refine ⟨1, 1, by omega, ?_, ?_⟩
    · intro i hi; constructor <;> omega
    · intro i hi
      by_contra hn
      exact h ⟨1+i*1,memB.mpr ⟨⟨by omega,by omega⟩,hn⟩⟩
  have hfreeA : ¬ HasAP (A : Set ℕ) k := by
    rintro ⟨a,d,hd,ht⟩
    have h0 : a ∈ A := by simpa using ht 0 (by omega)
    exact hc ⟨a,d,hd,fun i hi => (memA.mp (ht i hi)).1,
      fun i hi => (memA.mp (ht i hi)).2.trans (memA.mp h0).2.symm⟩
  have hfreeB : ¬ HasAP (B : Set ℕ) k := by
    rintro ⟨a,d,hd,ht⟩
    have h0 : a ∈ B := by simpa using ht 0 (by omega)
    apply hc
    refine ⟨a,d,hd,fun i hi => (memB.mp (ht i hi)).1,?_⟩
    intro i hi
    have h1 := (memB.mp (ht i hi)).2
    have h2 := (memB.mp h0).2
    revert h1 h2
    cases c (a+i*d) <;> cases c a <;> cases c 1 <;> simp_all
  have Apos : A ⊆ I := Finset.filter_subset _ _
  have Bpos : B ⊆ I := Finset.filter_subset _ _
  have hsum := add_le_add (amp A ha Apos hfreeA) (amp B hb Bpos hfreeB)
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (fun _ x y => (memB.mp y).2 (memA.mp x).2)
  have unionAB : A ∪ B = I := by ext n; simp [A,B]; tauto
  have cardAB : A.card + B.card = N := by
    rw [← Finset.card_union_of_disjoint hdis,unionAB]; simp [I]
  have massAB : (∑ n ∈ A, (1:ℝ)/(n:ℝ)) + (∑ n ∈ B, (1:ℝ)/(n:ℝ)) =
      ∑ n ∈ I, (1:ℝ)/(n:ℝ) := by rw [← Finset.sum_union hdis,unionAB]
  have aone : A.min' ha = 1 := le_antisymm (Finset.min'_le _ _ A1) (memA.mp (Finset.min'_mem _ _)).1.1
  have btwo : 2 ≤ B.min' hb := by
    have h := memB.mp (Finset.min'_mem B hb)
    have hne : B.min' hb ≠ 1 := by intro he; exact h.2 (congrArg c he)
    omega
  have recipB : (1:ℝ)/(B.min' hb : ℝ) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast btwo
  have cadd : (A.card : ℝ) + (B.card : ℝ) = (N:ℝ) := by exact_mod_cast cardAB
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ratio : (A.card:ℝ)/(2*(N:ℝ))+(B.card:ℝ)/(2*(N:ℝ)) = 1/2 := by
    rw [← add_div,cadd]; field_simp
  have sumratio : (1 - (A.card:ℝ)/(2*(N:ℝ)))*(F-1) +
      (1 - (B.card:ℝ)/(2*(N:ℝ)))*(F-1) = (3/2)*(F-1) := by
    rw [← add_mul]; have : (1-(A.card:ℝ)/(2*(N:ℝ))) + (1-(B.card:ℝ)/(2*(N:ℝ))) = 3/2 := by linarith
    rw [this]
  rw [massAB,aone] at hsum
  simp only [Nat.cast_one, div_one] at hsum
  have hval : (harmonic N : ℝ) = ∑ n ∈ I, (1:ℝ)/(n:ℝ) := by
    simp only [I, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  linarith only [hsum,recipB,sumratio,hval]

private theorem k_lt_threshold (k : ℕ) (hk : 3 ≤ k) : k < W k := by
  obtain ⟨a,d,hd,hb,hc⟩ := Darby169.WFinite.board_W_good k (fun n => decide (n=1))
  by_contra! h
  have hpos : 1 ≤ a := by simpa using (hb 0 (by omega)).1
  have hend := (hb (k-1) (by omega)).2
  have hdist := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
  simp only [Nat.mul_one] at hdist
  have ha : a=1 := by omega
  have hn1 : a+1*d ≠ 1 := by omega
  have heq : decide (a+1*d=1) = true := (hc 1 (by omega)).trans (by simp [ha])
  exact hn1 (of_decide_eq_true heq)

/-- Finite harmonic bound obtained by keeping the harmonic sum in the
critical-coloring argument before passing to the logarithm. -/
theorem two_thirds_harmonic (k : ℕ) (hk : 3 ≤ k) :
    ENNReal.ofReal ((2/3:ℝ) * (harmonic (W k-1) : ℝ)) ≤ f k := by
  by_cases ht : f k = ⊤
  · simp [ht]
  have hn := k_lt_threshold k hk
  obtain ⟨c,hc⟩ := Darby169.Coloring.exists_critical k hk (by omega)
  have bound := sum_partition k (W k-1) hk (by omega) c hc (f k).toReal (by
    intro C hC hr hf
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      F169.Radix.color_amp hk (show 0 < W k-1 by omega) ht C hC hr hf)
  simpa [ENNReal.ofReal_toReal ht] using ENNReal.ofReal_le_ofReal bound

/-- The coloring with classes {1,2,5} and {3,4,6} on [1,6] has no
monochromatic 3-term progression. Thus it has none of length k ≥ 3. -/
private theorem six_lt_threshold (k : ℕ) (hk : 3 ≤ k) : 6 < W k := by
  let red (n : ℕ) := n=1 ∨ n=2 ∨ n=5
  obtain ⟨a,d,hd,hb,hc⟩ := Darby169.WFinite.board_W_good k (fun n => decide (red n))
  by_contra! hW
  have hpos : 1 ≤ a := by simpa using (hb 0 (by omega)).1
  have hlast := (hb 2 (by omega)).2
  have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega)
  by_cases hr : red a
  · have h1' : red (a+1*d) := of_decide_eq_true (h1.trans (by simp [hr]))
    have h2' : red (a+2*d) := of_decide_eq_true (h2.trans (by simp [hr]))
    dsimp [red] at hr h1' h2'
    omega
  · have h1' : ¬red (a+1*d) := of_decide_eq_false (h1.trans (by simp [hr]))
    have h2' : ¬red (a+2*d) := of_decide_eq_false (h2.trans (by simp [hr]))
    dsimp [red] at hr h1' h2'
    omega

/-- Mathlib's Euler--Mascheroni lower sequence gives a uniform positive offset
between the harmonic number and the logarithm at the actual threshold. -/
theorem two_thirds_log_add_third (k : ℕ) (hk : 3 ≤ k) :
    ENNReal.ofReal ((2/3:ℝ) * Real.log (W k : ℝ) + 1/3) < f k := by
  have hW := six_lt_threshold k hk
  have hseq := Real.one_half_lt_eulerMascheroniSeq_six.trans_le
    (Real.strictMono_eulerMascheroniSeq.monotone (show 6 ≤ W k - 1 by omega))
  rw [Real.eulerMascheroniSeq] at hseq
  have hsum : ((W k-1 : ℕ) : ℝ) + 1 = (W k : ℝ) := by
    exact_mod_cast (show W k-1+1=W k by omega)
  rw [hsum] at hseq
  apply lt_of_lt_of_le _ (two_thirds_harmonic k hk)
  apply ENNReal.ofReal_lt_ofReal_iff'.mpr
  have hp := Darby169.WFinite.log_W_pos (k:=k) (by omega)
  constructor <;> linarith

#print axioms two_thirds_harmonic
#print axioms two_thirds_log_add_third
end F169
