import BlockMasks
namespace Erdos169Residues
open Finset

def radius {n : ℕ} (x : Fin n → ℤ) : ℤ := ∑ j, x j^2

private theorem affine_radius {n : ℕ} (x v : Fin n → ℤ) (i : ℕ) :
    radius (fun j => x j+(i:ℤ)*v j) =
      quad (radius x) (2*∑ j, x j*v j) (radius v) i := by
  unfold radius quad
  have expan (j : Fin n) : (x j+(i:ℤ)*v j)^2 =
      x j^2 + (i:ℤ)*(2*(x j*v j))+((i:ℤ)*i)*(v j)^2 := by ring
  simp_rw [expan]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]

/-- Any affine progression of digit vectors satisfying both actual radial
tests throughout is constant in every coordinate. -/
theorem accepted_vector_progression_constant (s : Stage) (hs : s∈witnessRows)
    {n : ℕ} (x v : Fin n → ℤ) (shift : ℤ)
    (low : ∀ (i : ℕ), i<5 → accepted s.filters (radius (fun j => x j+(i:ℤ)*v j)-shift))
    (high : ∀ (i : ℕ), i<5 → (radius (fun j => x j+(i:ℤ)*v j)+s.offset)/modulus s.filters ∈ s.high) :
    ∀j, v j=0 := by
  intro j
  by_contra h
  have hj : 0 < (v j)^2 := sq_pos_of_ne_zero h
  have ge : (v j)^2 ≤ radius v :=
    Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
  apply witness_row_forbids_quadratic s hs (radius x) (2*∑ k, x k*v k) (radius v) shift
    (by omega) (lt_of_lt_of_le hj ge)
  · intro i hi; simpa only [affine_radius] using low i hi
  · intro i hi; simpa only [affine_radius] using high i hi

#print axioms accepted_vector_progression_constant
end Erdos169Residues
