import FiberCounts
import Mathlib.Algebra.Polynomial.Coeff

namespace Erdos169SelectedRows
open Finset Erdos169OriginalBlocks Erdos169Residues Erdos169DigitLifting Polynomial

/-- For any finite alphabets, a product of digit polynomials counts vectors
whose total degree belongs to K. Taking K as a set handles overlapping bands. -/
theorem coefficients_count_vectors {n : ℕ} {D : Type*} [DecidableEq D]
    (A : Fin n → Finset D) (e : Fin n → D → ℕ) (K : Finset ℕ) :
    ((Fintype.piFinset A).filter (fun v => (∑ i, e i (v i)) ∈ K)).card =
      ∑ k ∈ K, (∏ i, ∑ x ∈ A i, (X : Polynomial ℕ)^(e i x)).coeff k := by
  classical
  let total := fun v : Fin n → D => ∑ i, e i (v i)
  have one (k : ℕ) : (∏ i, ∑ x ∈ A i, (X : Polynomial ℕ)^(e i x)).coeff k =
      ((Fintype.piFinset A).filter (fun v => total v = k)).card := by
    rw [Finset.prod_univ_sum]
    simp only [Finset.prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, card_filter,total]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : k = ∑ i, e i (v i)
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [one]
  exact (Finset.sum_card_fiberwise_eq_card_filter (Fintype.piFinset A) K total).symm

noncomputable def rowAlphabet (r : Row) (flip : Fin r.dim → Bool) (j : Fin r.dim) :
    Finset (Fin (2*r.m+1)) := by
  classical
  exact univ.filter (fun x => j.val+1 < r.dim → Allowed r.radix r.m (orient r.m x.val (flip j)))

def squareBinDegree (r : Row) (b : BinRow) (x : Fin (2*r.m+1)) : ℕ :=
  (((x.val-(r.m:ℤ))^2) / b.step).toNat

def acceptedDegrees (b : BinRow) : Finset ℕ :=
  b.bands.toFinset.biUnion (fun a => Finset.Ico a.1.toNat a.2.toNat)

noncomputable def rowCountPolynomial (r : Row) (b : BinRow) (flip : Fin r.dim → Bool) : Polynomial ℕ :=
  ∏ j, ∑ x ∈ rowAlphabet r flip j, X^(squareBinDegree r b x)

private theorem degree_mem (b : BinRow) (k : ℕ) : k ∈ acceptedDegrees b ↔
    ∃ a ∈ b.bands, a.1 ≤ (k:ℤ) ∧ (k:ℤ) < a.2 := by
  simp only [acceptedDegrees, mem_biUnion,List.mem_toFinset,mem_Ico]
  constructor
  · rintro ⟨a,ha,hl,hu⟩
    exact ⟨a,ha,by omega,by omega⟩
  · rintro ⟨a,ha,hl,hu⟩
    exact ⟨a,ha,by omega,by omega⟩

/-- The coefficient identity for the actual unrestricted leading digit,
coordinate orientations and the quantized radius bands used in the witness. -/
theorem preMaskPool_coefficients (r : Row) (b : BinRow) (hb : 0<b.step)
    (flip : Fin r.dim → Bool) :
    (preMaskPool r b flip).card = ∑ k ∈ acceptedDegrees b, (rowCountPolynomial r b flip).coeff k := by
  classical
  have total (v : Digits r) : ((∑ j, squareBinDegree r b (v j):ℕ):ℤ) = binIndex (centered r v) b.step := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Int.toNat_of_nonneg (Int.ediv_nonneg (sq_nonneg _) hb.le)
  have eq : preMaskPool r b flip = (Fintype.piFinset (rowAlphabet r flip)).filter
      (fun v => (∑ j, squareBinDegree r b (v j)) ∈ acceptedDegrees b) := by
    ext v
    simp only [preMaskPool,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,rowAlphabet,
      degree_mem,total]
  rw [eq]
  exact coefficients_count_vectors (rowAlphabet r flip) (fun _ x => squareBinDegree r b x) (acceptedDegrees b)

/-- One common factor for all lower positions, and one fully unrestricted factor. -/
noncomputable def lowerCountPolynomial (r : Row) (b : BinRow) : Polynomial ℕ := by
  classical
  exact ∑ x ∈ (univ : Finset (Fin (2*r.m+1))).filter (fun x => Allowed r.radix r.m (x.val:ℤ)), X^(squareBinDegree r b x)

noncomputable def upperCountPolynomial (r : Row) (b : BinRow) : Polynomial ℕ :=
  ∑ x : Fin (2*r.m+1), X^(squareBinDegree r b x)

private theorem low_factor (r : Row) (b : BinRow) (flip : Fin r.dim → Bool)
    (j : Fin r.dim) (hj : j.val+1<r.dim) :
    (∑ x ∈ rowAlphabet r flip j, (X : Polynomial ℕ)^(squareBinDegree r b x)) = lowerCountPolynomial r b := by
  classical
  cases h : flip j with
  | false => simp [rowAlphabet,lowerCountPolynomial,hj,h,orient]
  | true =>
    have reflected (x : Fin (2*r.m+1)) : ((x.rev.val:ℕ):ℤ)=2*(r.m:ℤ)-(x.val:ℤ) := by
      rw [Fin.val_rev]
      have bound := x.isLt
      omega
    unfold lowerCountPolynomial
    refine Finset.sum_equiv Fin.revPerm ?_ ?_
    · intro x
      change x∈rowAlphabet r flip j ↔ x.rev ∈ _
      simp only [rowAlphabet, mem_filter, mem_univ,true_and, hj, true_implies,h,orient,if_true]
      rw [reflected]
    · intro x _
      change (X : Polynomial ℕ)^squareBinDegree r b x = X^squareBinDegree r b x.rev
      have squares : ((x.val:ℤ)-r.m)^2=((x.rev.val:ℤ)-r.m)^2 := by rw [reflected]; ring
      simp only [squareBinDegree,squares]

/-- Reflection preserves digit multiplicities at each squared radius. In
positive dimension the exact row polynomial is the powered lower factor
multiplied by the free leading digit factor. -/
theorem powered_row_polynomial (r : Row) (b : BinRow) (flip : Fin r.dim → Bool) (hd : 0<r.dim) :
    rowCountPolynomial r b flip = (lowerCountPolynomial r b)^(r.dim-1) * upperCountPolynomial r b := by
  classical
  rcases r with ⟨origin,m,d⟩
  cases d with
  | zero => contradiction
  | succ n =>
    let r : Row := ⟨origin,m,n+1⟩
    change (∏ j : Fin (n+1), ∑ x ∈ rowAlphabet r flip j, (X : Polynomial ℕ)^squareBinDegree r b x) =
      (lowerCountPolynomial r b)^n * upperCountPolynomial r b
    rw [Fin.prod_univ_castSucc]
    congr 1
    · calc
        _ = ∏ _j : Fin n, lowerCountPolynomial r b := by
          apply Finset.prod_congr rfl
          intro j _
          apply low_factor
          change j.val+1<n+1
          omega
        _ = _ := by simp
    · have h : ¬ n+1<r.dim := by simp [r]
      simp [rowAlphabet,upperCountPolynomial,h]

/-- All remaining terms here are integer coefficients of two explicit digit
polynomials. No enumeration of vectors or shifts is required by the formula. -/
theorem counted_pool_power (r : Row) (b : BinRow) (hb : 0<b.step) (hd : 0<r.dim)
    (flip : Fin r.dim → Bool) :
    (preMaskPool r b flip).card =
      ∑ k ∈ acceptedDegrees b, ((lowerCountPolynomial r b)^(r.dim-1) * upperCountPolynomial r b).coeff k := by
  rw [preMaskPool_coefficients r b hb flip, powered_row_polynomial r b flip hd]

open scoped CeilDiv

noncomputable def poweredMinimum (r : Row) : ℕ :=
  let b := selectorFor refinedBins r
  let H := ∑ k ∈ acceptedDegrees b,
    ((lowerCountPolynomial r b)^(r.dim-1)*upperCountPolynomial r b).coeff k
  (H * maskSize b.stage.filters) ⌈/⌉ radixSize b.stage.filters

set_option maxRecDepth 10000 in
private theorem positiveDims : rows.all (fun r => decide (0<r.dim)) = true := by decide +kernel

attribute [local irreducible] rows refinedBins originalFiber rowFiber

private theorem good_parameters (r : Row) (hr : r∈rows) :
    0<r.dim ∧ 0<(selectorFor refinedBins r).step := by
  have len : rows.length=refinedBins.length := by simpa using congrArg List.length geometry_dimensions.2
  have idx : rows.idxOf r < refinedBins.length := len ▸ List.idxOf_lt_length_iff.mpr hr
  have member : selectorFor refinedBins r ∈ refinedBins := by
    simp only [selectorFor,List.getElem?_eq_getElem idx,Option.getD_some,List.getElem_mem]
  have h := (audited_selector (selectorFor refinedBins r) (Or.inr member)).2
  have facts := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  exact ⟨of_decide_eq_true (List.all_eq_true.mp positiveDims r hr),facts.1⟩

/-- The 156 actual row pools and their shifts have been eliminated from the
lower bound. Only explicit polynomial coefficients and integer operations
occur on the left. The inequality holds for any per-coordinate orientations. -/
theorem refined_inner_powered_count (flip : (r : Row) → Fin r.dim → Bool) :
    ∃ shift : Row → ℤ, ¬ OMA.S_erdos_169.HasAP (refinedInner flip shift : Set ℕ) 5 ∧
      4^62+(rows.map poweredMinimum).sum ≤ (refinedInner flip shift).card := by
  have eq : rows.map (fun r => minimumRowCount r (flip r)) = rows.map poweredMinimum := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨dim,step⟩ := good_parameters r hr
    simp only [minimumRowCount,poweredMinimum,counted_pool_power _ _ step dim]
  rw [←eq]
  exact refined_inner_cardinality flip

#print axioms counted_pool_power
#print axioms refined_inner_powered_count
end Erdos169SelectedRows
