import ProductTail
import GreedyFive
import TailArithmetic

open Finset OMA.S_erdos_169

namespace Erdos169ProductTail

/-- All n-place index words, allowing leading zeros. -/
def indices : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => ((indices n) ×ˢ (Finset.range 4)).image (fun p => 5*p.1+p.2)

private theorem digit_inj (n : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => 5*p.1+p.2) ((indices n ×ˢ range 4 : Finset _) : Set _) := by
  rintro ⟨x,d⟩ hx ⟨y,e⟩ hy eq
  have hd := mem_range.mp (mem_product.mp hx).2
  have he := mem_range.mp (mem_product.mp hy).2
  change 5*x+d=5*y+e at eq
  have e1 : x=y := by omega
  have e2 : d=e := by omega
  simp [e1,e2]

theorem indices_card (n : ℕ) : (indices n).card = 4^n := by
  induction n with
  | zero => simp [indices]
  | succ n ih => rw [indices, card_image_of_injOn (digit_inj n), card_product, card_range, ih,pow_succ]

theorem indices_zero (n : ℕ) : 0 ∈ indices n := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n ih => exact mem_image.mpr ⟨(0,0),mem_product.mpr ⟨ih,mem_range.mpr (by decide)⟩,rfl⟩

theorem indices_word {n j : ℕ} (h : j ∈ indices n) : GreedyFive.Word j := by
  induction n generalizing j with
  | zero => have e : j=0 := mem_singleton.mp h; exact e ▸ GreedyFive.Word.zero
  | succ n ih =>
    obtain ⟨⟨a,d⟩,had,rfl⟩ := mem_image.mp h
    exact GreedyFive.Word.push (ih (mem_product.mp had).1) (mem_range.mp (mem_product.mp had).2)

theorem indices_free (n : ℕ) : ¬ HasAP (indices n : Set ℕ) 5 := by
  rintro ⟨a,d,hd,H⟩
  have := GreedyFive.free a d (fun i hi => indices_word (H i hi))
  omega

private def children (g : ℕ → ℕ) (q : ℕ) := g (5*q)+g (5*q+1)+g (5*q+2)+g (5*q+3)

private theorem tree_last (g : ℕ → ℕ) (n q : ℕ) :
    treeSum g (n+1) q = treeSum (children g) n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp only [treeSum, ← ih]

theorem tree_sum_eq (g : ℕ → ℕ) (n : ℕ) : ∑ j ∈ indices n, g j = treeSum g n 0 := by
  induction n generalizing g with
  | zero => simp [indices, treeSum]
  | succ n ih =>
    rw [indices, sum_image (digit_inj n), sum_product, tree_last, ← ih]
    apply sum_congr rfl
    intro j _
    simp [children, sum_range_succ, add_assoc]

attribute [local irreducible] indices treeSum

private theorem card_positive (n : ℕ) : ((indices n).erase 0).card = 4^n-1 := by
  rw [card_erase_of_mem (indices_zero n),indices_card]
theorem positive_copies : ((indices 8).erase 0).card = 65535 :=
  (card_positive 8).trans (by decide)

private theorem payment_bound {j : ℕ} (hj : j ≠ 0) :
    (payment j : ℝ) / scale ≤ (capacity : ℝ) / (endPoint*(2*j+1) : ℕ) := by
  rw [payment,if_neg hj]
  have h := Nat.cast_div_le (α:=ℝ) (m:=capacity*scale) (n:=endPoint*(2*j+1))
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  have hn : 0 < (scale:ℝ) := by norm_num [scale]
  push_cast
  field_simp

private theorem erase_payment (J : Finset ℕ) (h0 : 0 ∈ J) :
    ∑ j ∈ J.erase 0, payment j = ∑ j ∈ J, payment j := by
  have zeroPayment : payment 0 = 0 := rfl
  simpa only [zeroPayment,add_zero] using sum_erase_add J payment h0

private theorem aggregate_bound (J : Finset ℕ) (h0 : 0 ∈ J) :
    ((∑ j ∈ J, payment j : ℕ) : ℝ)/scale ≤
      ∑ j ∈ J.erase 0, (capacity:ℝ)/(endPoint*(2*j+1) : ℕ) := by
  rw [← erase_payment J h0, Nat.cast_sum, sum_div]
  apply Finset.sum_le_sum
  intro j hj
  exact payment_bound (mem_erase.mp hj).1

private theorem sums_bound (n : ℕ) :
    (treeSum payment n 0:ℝ)/scale ≤
      ∑ j ∈ (indices n).erase 0, (capacity:ℝ)/(endPoint*(2*j+1) : ℕ) := by
  rw [← tree_sum_eq]
  exact aggregate_bound _ (indices_zero n)

/-- The certified lower bound on the added mass uses every one of the 65,535
nonzero translated copy indices. The finite arithmetic is evaluated in the kernel. -/
theorem added_floor :
    (98548640302346256053854:ℝ)/10^32 <
       ∑ j ∈ (indices 8).erase 0, (capacity:ℝ)/(endPoint*(2*j+1) : ℕ) := by
  have h := sums_bound 8
  rw [exact_payment] at h
  exact lt_of_lt_of_le (by norm_num [scale]) h

/-- Conditional numerical transfer to the board's f(5). The remaining premises
are exactly the geometric support, progression, base mass and capacity inputs. -/
theorem five_numerical_transfer (F : ℕ → Finset ℕ)
    (support : ∀ j ∈ indices 8, ∀ x ∈ F j, 0 < x ∧ x ≤ endPoint)
    (inner : ∀ j ∈ indices 8, ¬ HasAP (F j : Set ℕ) 5)
    (card : ∀ j ∈ (indices 8).erase 0, capacity ≤ (F j).card)
    (base : (787231453851504853641384102723189:ℝ)/10^32 ≤ mass (F 0)) :
    ENNReal.ofReal ((787231453950053493943730358777043:ℝ)/10^32) < f 5 := by
  have hsum := product_floor_le_f (J:=indices 8) (F:=F) (N:=endPoint) (C:=capacity) (by decide : 0 < endPoint) (by decide : 2 ≤ 5)
    (indices_zero 8) support (indices_free 8) inner card
  refine lt_of_lt_of_le ?_ hsum
  apply ENNReal.ofReal_lt_ofReal_iff'.mpr
  constructor
  · linarith [added_floor]
  · linarith [added_floor]

#print axioms positive_copies
#print axioms added_floor
#print axioms five_numerical_transfer
end Erdos169ProductTail
