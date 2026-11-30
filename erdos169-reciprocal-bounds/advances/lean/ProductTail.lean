import OMAStatements.S_erdos_169

open Finset OMA.S_erdos_169

namespace Erdos169ProductTail

/-- A separate finite fiber at each index, translated by the index times the stride. -/
def blocks (b : ℕ) (J : Finset ℕ) (F : ℕ → Finset ℕ) : Finset ℕ :=
  J.biUnion (fun j => (F j).image (fun a => b*j+a))

private theorem multiple_small {b z v : ℤ} (hb : 0 < b)
    (hz : -b < z ∧ z < b) (hv : z = b*v) : z = 0 := by
  rcases lt_trichotomy v 0 with h | h | h
  · have := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) hb.le
    omega
  · simp [hv,h]
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) hb.le
    omega

/-- Separate fibers may optimize different objectives. The union is progression-free
when each fiber and the index set are progression-free, and the stride is at least 2N. -/
theorem blocks_free {N b k : ℕ} {J : Finset ℕ} {F : ℕ → Finset ℕ}
    (hN : 0 < N) (hb : 2*N ≤ b) (hk : 2 ≤ k)
    (support : ∀ j ∈ J, ∀ x ∈ F j, 0 < x ∧ x ≤ N)
    (outer : ¬ HasAP (J : Set ℕ) k) (inner : ∀ j ∈ J, ¬ HasAP (F j : Set ℕ) k) :
    ¬ HasAP (blocks b J F : Set ℕ) k := by
  rintro ⟨a,d,hd,H⟩
  have h (i : Fin k) : ∃ j ∈ J, ∃ x ∈ F j, b*j+x = a+i.val*d := by
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp (H i i.isLt)
    obtain ⟨x,hx,hxy⟩ := mem_image.mp hx
    exact ⟨j,hj,x,hx,hxy⟩
  choose j hj x hx eq using h
  let X (i : ℕ) : ℤ := if h : i < k then (x ⟨i,h⟩ : ℕ) else 0
  let Y (i : ℕ) : ℤ := if h : i < k then (j ⟨i,h⟩ : ℕ) else 0
  have terms (i : ℕ) (hi : i < k) : (b : ℤ)*Y i + X i = a+(i:ℤ)*d := by
    simp only [X,Y,dif_pos hi]; exact_mod_cast eq ⟨i,hi⟩
  have bounds (i : ℕ) (hi : i < k) : 0 < X i ∧ X i ≤ (N:ℤ) := by
    simp only [X,dif_pos hi]; exact_mod_cast support _ (hj ⟨i,hi⟩) _ (hx ⟨i,hi⟩)
  let u := X 1 - X 0
  let v := Y 1 - Y 0
  have e0 := terms 0 (by omega)
  have e1 := terms 1 (by omega)
  simp at e0 e1
  have tEq : (d:ℤ) = b*v + u := by dsimp [v,u]; linarith [e0,e1]
  have bpos : 0 < (b:ℤ) := by omega
  have eX0 := bounds 0 (by omega)
  have eX1 := bounds 1 (by omega)
  have vpos : 0 ≤ v := by
    by_contra! hneg
    have := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) bpos.le
    dsimp [u] at tEq
    nlinarith
  have du (i : ℕ) (hi : i+1 < k) : X (i+1) - X i = u := by
    have ei := terms i (by omega)
    have ej := terms (i+1) hi
    push_cast at ej
    let z := X (i+1) - X i - u
    have hdiv : z = (b:ℤ) * (v-(Y (i+1)-Y i)) := by dsimp [z]; linarith [ei,ej,tEq]
    have hsmall : -(b:ℤ) < z ∧ z < (b:ℤ) := by
      dsimp [z,u]
      have bi := bounds i (by omega)
      have bj := bounds (i+1) hi
      omega
    have := multiple_small bpos hsmall hdiv
    dsimp [z] at this; omega
  have xl (i : ℕ) (hi : i < k) : X i = X 0 + (i:ℤ)*u := by
    induction i with
    | zero => simp
    | succ n IH =>
      have e := du n hi; have p := IH (by omega); push_cast; linarith
  have yl (i : ℕ) (hi : i < k) : Y i = Y 0 + (i:ℤ)*v := by
    have ei := terms i hi
    have ex := xl i hi
    have ze : (b:ℤ) * Y i = b * (Y 0 + (i:ℤ)*v) := by
      rw [tEq] at ei
      linear_combination ei - e0 - ex
    exact mul_left_cancel₀ (ne_of_gt bpos) ze
  let j0 := j ⟨0,by omega⟩
  let x0 := x ⟨0,by omega⟩
  have izero : 0 < k := by omega
  have yterms (i : ℕ) (hi : i < k) : j ⟨i,hi⟩ = j0+i*v.toNat := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg vpos]
    simpa [Y,hi,izero,j0] using yl i hi
  have vz : v.toNat = 0 := by
    by_contra! hp
    exact outer ⟨j0,v.toNat,by omega,fun i hi => (yterms i hi) ▸ hj ⟨i,hi⟩⟩
  have iz (i : ℕ) (hi : i < k) : j ⟨i,hi⟩ = j0 := by simpa [vz] using yterms i hi
  apply inner j0 (hj ⟨0,izero⟩)
  refine ⟨x0,d,hd,?_⟩
  intro i hi
  have e := eq ⟨i,hi⟩
  rw [iz i hi] at e
  have e' := eq ⟨0,izero⟩
  change b*j0+x0=a+0*d at e'
  have xx : x0+i*d=x ⟨i,hi⟩ := by change b*j0+x ⟨i,hi⟩=a+i*d at e; omega
  rw [xx, ← iz i hi]
  exact hx ⟨i,hi⟩


/-- A finite harmonic sum in the units used in the product-tail verifier. -/
noncomputable def mass (S : Finset ℕ) : ℝ := ∑ x ∈ S, 1 / (x:ℝ)

private theorem order_point {N b i j x y : ℕ} (hN : 0 < N) (hb : 2*N ≤ b)
    (ij : i < j) (hx : x ≤ N) : b*i+x < b*j+y := by
  have gap := Nat.mul_le_mul_left b (show i+1 ≤ j by omega)
  rw [Nat.mul_add,Nat.mul_one] at gap
  omega

theorem mass_blocks {N b : ℕ} {J : Finset ℕ} {F : ℕ → Finset ℕ}
    (hN : 0 < N) (hb : 2*N ≤ b)
    (support : ∀ j ∈ J, ∀ x ∈ F j, 0 < x ∧ x ≤ N) :
    mass (blocks b J F) = ∑ j ∈ J, ∑ x ∈ F j, 1 / ((b*j+x:ℕ):ℝ) := by
  classical
  unfold mass blocks
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    apply sum_image; intro x _ y _ eq; simpa using eq
  · intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    rintro z zi zj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp zi
    obtain ⟨y,hy,eq⟩ := mem_image.mp zj
    rcases lt_or_gt_of_ne ne with h | h
    · exact (ne_of_lt (order_point hN hb h (support i hi x hx).2)) eq.symm
    · exact (ne_of_lt (order_point hN hb h (support j hj y hy).2)) eq

/-- A harmonic-mass lower bound on the zero fiber and a common cardinality
bound C on the remaining fibers give the precise finite sum used by the checker. -/
theorem product_mass {N C : ℕ} {J : Finset ℕ} {F : ℕ → Finset ℕ}
    (hN : 0 < N) (h0 : 0 ∈ J)
    (support : ∀ j ∈ J, ∀ x ∈ F j, 0 < x ∧ x ≤ N)
    (card : ∀ j ∈ J.erase 0, C ≤ (F j).card) :
    mass (F 0) + (∑ j ∈ J.erase 0, (C:ℝ) / (N * (2*j+1:ℕ) : ℕ)) ≤
    mass (blocks (2*N) J F) := by
  classical
  rw [mass_blocks hN (le_refl _) support,
      ← Finset.sum_erase_add _ _ h0, add_comm]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    have hj' := (mem_erase.mp hj).2
    let denom : ℕ := N*(2*j+1)
    have hd : 0 < denom := Nat.mul_pos hN (by omega)
    calc
      (C:ℝ) / (denom:ℝ) ≤ ((F j).card:ℝ) / (denom:ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast card j hj) (by positivity)
      _ = ∑ x ∈ F j, (1:ℝ) / denom := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨pos,up⟩ := support j hj' x hx
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show 2*N*j+x ≤ denom by dsimp [denom]; nlinarith)
  · simp [mass]

private theorem finite_mass_le {k : ℕ} {S : Finset ℕ}
    (pos : ∀ x ∈ S, 0 < x) (free : ¬ HasAP (S : Set ℕ) k) :
    ENNReal.ofReal (mass S) ≤ f k := by
  have h : (∑' n : (S : Set ℕ), (1:ENNReal)/(n:ℕ)) ≤ f k :=
    le_iSup_of_le (S : Set ℕ) (le_iSup_of_le ⟨pos,free⟩ le_rfl)
  rw [tsum_fintype] at h
  refine le_trans ?_ ((Finset.sum_finset_coe (fun n : ℕ => (1:ENNReal)/n) S).symm.le.trans h)
  unfold mass
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  apply Finset.sum_le_sum
  intro n hn
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast pos n hn)]
  simp

theorem product_floor_le_f {N C k : ℕ} {J : Finset ℕ} {F : ℕ → Finset ℕ}
    (hN : 0 < N) (hk : 2 ≤ k) (h0 : 0 ∈ J)
    (support : ∀ j ∈ J, ∀ x ∈ F j, 0 < x ∧ x ≤ N)
    (outer : ¬ HasAP (J : Set ℕ) k) (inner : ∀ j ∈ J, ¬ HasAP (F j : Set ℕ) k)
    (card : ∀ j ∈ J.erase 0, C ≤ (F j).card) :
    ENNReal.ofReal (mass (F 0) + ∑ j ∈ J.erase 0, (C:ℝ) / (N*(2*j+1:ℕ) : ℕ)) ≤ f k := by
  apply (ENNReal.ofReal_le_ofReal (product_mass hN h0 support card)).trans
  apply finite_mass_le _ (blocks_free hN (le_refl _) hk support outer inner)
  intro z hz
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  have := (support j hj x hx).1
  omega

#print axioms product_floor_le_f
end Erdos169ProductTail
