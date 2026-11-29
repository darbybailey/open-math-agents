import OMAStatements.S_oeis_a255517
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Set Topology

namespace OMA.R_oeis_a255517_R1

namespace ParentCount

theorem exp_le_slots (k : ℕ) (hk : 0 < k) : Real.exp 1 ≤ (1+1/(k:ℝ))^(k+1) := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  let u : ℝ := 1+1/(k:ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hl := Real.one_sub_inv_le_log_of_pos hu
  have hk1 : 0 < (k:ℝ)+1 := by positivity
  have hi : ((k:ℝ)+1)*(1-u⁻¹) = 1 := by
    dsimp [u]
    field_simp
    <;> ring
  have hlog : 1 ≤ (↑(k+1 : ℕ):ℝ)*Real.log u := by
    rw [Nat.cast_add, Nat.cast_one]
    simpa only [hi] using mul_le_mul_of_nonneg_left hl hk1.le
  have ht := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_nat_mul, Real.exp_log hu] at ht

/-- A parent-map count for labeled trees gives the open upper bound H2. -/
theorem bound (k n : ℕ) (hk : 0 < k) (a : ℝ)
    (ha : a ≤ ((n:ℝ)*(k:ℝ))^n / (n.factorial:ℝ)) :
    a ≤ ((k:ℝ)*(1+1/(k:ℝ))^(k+1))^n := by
  have h := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) n
  have he : Real.exp (n:ℝ) = (Real.exp 1)^n := by simpa using Real.exp_nat_mul 1 n
  rw [he] at h
  calc
    a ≤ _ := ha
    _ = (k:ℝ)^n * ((n:ℝ)^n / (n.factorial:ℝ)) := by rw [mul_pow]; ring
    _ ≤ (k:ℝ)^n * (Real.exp 1)^n := by gcongr
    _ ≤ (k:ℝ)^n * ((1+1/(k:ℝ))^(k+1))^n := by
      gcongr
      exact exp_le_slots k hk
    _ = _ := by rw [mul_pow]


end ParentCount

namespace A255517.ParentEncoding

open SimpleGraph SimpleGraph.Walk
open OMA.S_oeis_a255517

/-- A rooted tree is determined by its immediate-predecessor map, including
the root as its unique fixed point. The path argument follows the proof of
Mathlib's IsTree.card_edgeFinset (Kyle Miller and contributors). -/
theorem exists_parent {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    ∃ p : V → V, (∀ x, p x = x ↔ x = r) ∧
      ∀ x y, G.Adj x y ↔ x ≠ y ∧ (p x = y ∨ p y = x) := by
  classical
  choose f hf hu using (hG.existsUnique_path · r)
  let p (x : V) := (f x).snd
  have fixp (x : V) : p x = x ↔ x = r := by
    constructor
    · contrapose!
      intro hx
      exact (adj_snd (p := f x) (not_nil_of_ne hx)).ne.symm
    · intro he
      subst x
      rw [show p r = (f r).snd from rfl, ← hu r nil IsPath.nil]
      rfl
  refine ⟨p, fixp, fun x y => ⟨fun h => ⟨h.ne, ?_⟩, ?_⟩⟩
  · wlog h' : (f x).length ≤ (f y).length generalizing x y
    · exact (this y x h.symm (le_of_not_ge h')).symm
    right
    change (f y).snd = x
    rw [← hu _ (.cons h.symm (f x)) ((cons_isPath_iff _ _).2 ⟨hf _, fun hy => ?contra⟩)]
    · simp
    case contra =>
      suffices (f x).takeUntil y hy = .cons h .nil by
        rw [← take_spec _ hy] at h'
        simp [this, hu _ _ ((hf _).dropUntil hy)] at h'
      refine (hG.existsUnique_path _ _).unique ((hf _).takeUntil _) ?_
      simp [h.ne]
  · rintro ⟨hne, h | h⟩
    · subst y
      exact adj_snd (not_nil_of_ne (by intro e; exact hne ((fixp x).2 e).symm))
    · subst x
      exact (adj_snd (p:=f y) (not_nil_of_ne (by intro e; exact hne ((fixp y).2 e)))).symm

theorem coding (n k : ℕ) (hk : 0 < k) :
    ∃ e : Presentation n k → (Fin n → Fin n) × (Fin n → Fin k), Function.Injective e := by
  classical
  let parent (t : Presentation n k) : Fin n → Fin n :=
    (exists_parent t.tree t.root).choose
  have parent_spec (t : Presentation n k) :
      (∀ x, parent t x = x ↔ x = t.root) ∧
      ∀ x y, t.graph.Adj x y ↔ x ≠ y ∧ (parent t x = y ∨ parent t y = x) :=
    (exists_parent t.tree t.root).choose_spec
  let codes (t : Presentation n k) : (Fin n → Fin n) × (Fin n → Fin k) :=
    (parent t, fun v => (t.color v).getD ⟨0,hk⟩)
  refine ⟨codes, ?_⟩
  intro a b h
  have hp : parent a = parent b := congrArg Prod.fst h
  have hc : (codes a).2 = (codes b).2 := congrArg Prod.snd h
  have hr : a.root = b.root :=
    ((parent_spec b).1 _).mp (hp ▸ ((parent_spec a).1 _).mpr rfl)
  have hg : a.graph = b.graph := by
    ext x y
    simp only [(parent_spec a).2, (parent_spec b).2, hp]
  have hcol : a.color = b.color := by
    funext x
    by_cases hx : x = a.root
    · rw [(a.uncolored x).2 hx, (b.uncolored x).2 (hx.trans hr)]
    · have ha := mt (a.uncolored x).1 hx
      have hb := mt (b.uncolored x).1 (fun e => hx (e.trans hr.symm))
      have hval := congrFun hc x
      change (a.color x).getD ⟨0,hk⟩ = (b.color x).getD ⟨0,hk⟩ at hval
      cases hax : a.color x <;> cases hbx : b.color x <;> simp_all
  cases a; cases b; congr

theorem rigid_upper (n k : ℕ) (hk : 0 < k) :
    Nat.card {t : Presentation n k // Rigid t} ≤ n^n*k^n := by
  obtain ⟨e, hi⟩ := coding n k hk
  have h := Nat.card_le_card_of_injective (fun t : {t : Presentation n k // Rigid t} =>
    e t.val) (hi.comp Subtype.val_injective)
  simpa [Nat.card_prod, Nat.card_fun] using h

/-- Upper growth bound for the exact count used in the board statement. -/
theorem column_upper (n k : ℕ) (hk : 0 < k) :
    (OMA.S_oeis_a255517.A n k : ℝ) ≤ ((k:ℝ)*(1+1/(k:ℝ))^(k+1))^n := by
  apply ParentCount.bound k n hk
  unfold OMA.S_oeis_a255517.A
  apply (Nat.cast_div_le).trans
  gcongr
  have hc := rigid_upper n k hk
  simp only [mul_pow]
  exact_mod_cast hc


end A255517.ParentEncoding

namespace BinomialMode


theorem step (N b i : ℕ) (hi : i < N) :
    (Nat.choose N (i+1) * b ^ (N - (i+1))) * ((i+1)*b) = (Nat.choose N i * b ^ (N - i)) * (N-i) := by
  have hsub : N - i = (N - (i+1)) + 1 := by omega
  calc
    _ = (N.choose (i+1) * (i+1)) * (b ^ (N-(i+1)) * b) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, ← pow_succ, ← hsub]; ring

theorem mode (b n i : ℕ) (hb : 0 < b) (hi : i ≤ (b+1)*n) :
    (Nat.choose ((b+1)*n) i * b ^ (((b+1)*n) - i)) ≤ (Nat.choose ((b+1)*n) n * b ^ (((b+1)*n) - n)) := by
  let N := (b+1)*n
  have hn : n ≤ N := by dsimp [N]; nlinarith
  have up (j : ℕ) (hj : j < n) : (Nat.choose N j * b ^ (N - j)) ≤ (Nat.choose N (j+1) * b ^ (N - (j+1))) := by
    have hjN : j < N := hj.trans_le hn
    have hd : (j+1)*b ≤ N-j := by
      have ht := Nat.mul_le_mul_right b (show j+1 ≤ n by omega)
      dsimp [N]; simp only [Nat.add_mul, Nat.one_mul] at ht ⊢; rw [Nat.mul_comm b n]; omega
    apply Nat.le_of_mul_le_mul_right (c := (j+1)*b) _ (by positivity)
    rw [step N b j hjN]
    exact Nat.mul_le_mul_left _ hd
  have down (j : ℕ) (hj : n ≤ j) (hjN : j < N) : (Nat.choose N (j+1) * b ^ (N - (j+1))) ≤ (Nat.choose N j * b ^ (N - j)) := by
    have hd : N-j ≤ (j+1)*b := by
      have ht := Nat.mul_le_mul_right b hj
      dsimp [N]; simp only [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm b n]; omega
    apply Nat.le_of_mul_le_mul_right (c := (j+1)*b) _ (by positivity)
    rw [step N b j hjN]
    exact Nat.mul_le_mul_left _ hd
  change (Nat.choose N i * b ^ (N - i)) ≤ (Nat.choose N n * b ^ (N - n))
  by_cases h : i ≤ n
  · exact Nat.le_induction (P := fun l _ => l ≤ n → (Nat.choose N i * b ^ (N - i)) ≤ (Nat.choose N l * b ^ (N - l))) (fun _ => le_rfl) (fun j hj ih hle =>
      (ih (by omega)).trans (up j (by omega))) n h (by omega)
  · have h' : n ≤ i := by omega
    exact Nat.le_induction (P := fun l _ => l ≤ N → (Nat.choose N l * b ^ (N - l)) ≤ (Nat.choose N n * b ^ (N - n))) (fun _ => le_rfl) (fun j hj ih hle =>
      (down j hj (by omega)).trans (ih (by omega))) i h' hi

theorem sum_bound (b n : ℕ) (hb : 0 < b) :
    (b+1)^((b+1)*n) ≤ (((b+1)*n)+1) * (Nat.choose ((b+1)*n) n * b ^ (((b+1)*n) - n)) := by
  let N := (b+1)*n
  have hsum := add_pow (1:ℕ) b N
  calc
    _ = ∑ i ∈ Finset.range (N+1), (Nat.choose N i * b ^ (N - i)) := by
      simpa [N, Nat.add_comm 1 b, Nat.mul_comm] using hsum
    _ ≤ ∑ _i ∈ Finset.range (N+1), (Nat.choose N n * b ^ (N - n)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mode b n i hb (by simpa [N] using Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = _ := by simp [N]

theorem lower_certificate (b n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    n * (b+1)^((b+1)*n) ≤ ((b+1)*n+1) * (b*n+1) *
      (Nat.choose ((b+1)*n) (n-1)) * b^(b*n) := by
  let N := (b+1)*n
  have he : N - n = b*n := by dsimp [N]; rw [Nat.add_mul, Nat.one_mul]; omega
  have he' : N - (n-1) = b*n+1 := by dsimp [N]; rw [Nat.add_mul, Nat.one_mul]; omega
  have ha := Nat.choose_succ_right_eq N (n-1)
  rw [show n-1+1=n by omega, he'] at ha
  calc
    _ ≤ n * ((N+1) * (Nat.choose N n * b ^ (N - n))) := Nat.mul_le_mul_left n (sum_bound b n hb)
    _ = (N+1) * (N.choose n * n) * b^(b*n) := by rw [he]; ring
    _ = _ := by rw [ha]; dsimp [N]; ring

end BinomialMode

open Filter Topology

namespace BinomialGrowth

/-- A polynomial factor costs nothing in the exponential rate. -/
theorem approach_rate (D K : ℝ) (hD : 0 < D) (hK : 0 < K) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n : ℕ, 0 < n → D^n ≤ K * (n:ℝ)^2 * f n)
    (x : ℝ) (hx : x < D) :
    ∃ n : ℕ, 0 < n ∧ x < (f n) ^ (1/(n:ℝ)) := by
  let y := (max x 0 + D)/2
  have hym : max x 0 < D := max_lt hx hD
  have hy : 0 < y := by dsimp [y]; linarith [le_max_right x (0:ℝ)]
  have hxy : x < y := by dsimp [y]; linarith [le_max_left x (0:ℝ)]
  have hyd : y < D := by dsimp [y]; linarith
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (div_nonneg hy.le hD.le) ((div_lt_one hD).2 hyd)
  have hev := hlim.eventually (gt_mem_nhds (show 0 < 1/K by positivity))
  obtain ⟨n, hn, hh⟩ := ((eventually_ge_atTop (1:ℕ)).and hev).exists
  have hn' : 0 < n := hn
  change (n:ℝ)^2 * (y/D)^n < 1/K at hh
  rw [div_pow, ← mul_div_assoc] at hh
  have hlt := (div_lt_div_iff₀ (pow_pos hD n) hK).1 hh
  have hp : 0 < K*(n:ℝ)^2 := by positivity
  have hyf : y^n < f n := by
    apply (fun hh => lt_of_mul_lt_mul_left hh hp.le)
    calc
      _ < D^n := by simpa [mul_assoc, mul_left_comm, mul_comm] using hlt
      _ ≤ _ := h n hn'
  refine ⟨n, hn', hxy.trans ?_⟩
  rw [one_div, Real.lt_rpow_inv_iff_of_pos hy.le (hf n) (by exact_mod_cast hn'), Real.rpow_natCast]
  exact hyf

end BinomialGrowth

namespace BinomialGrowth

theorem recover (cert : ∀ b n : ℕ, 0 < b → 0 < n →
    n * (b+1)^((b+1)*n) ≤ ((b+1)*n+1) * (b*n+1) *
    (Nat.choose ((b+1)*n) (n-1)) * b^(b*n))
    (k : ℕ) (hk : 2 ≤ k) (x : ℝ)
    (hx : x < (k:ℝ) * (1 + 1 / ((k-1 : ℕ) : ℝ))^(k-1)) :
    ∃ n : ℕ, 0 < n ∧ x < ((Nat.choose (k*n) (n-1) : ℝ) / n)^(1/(n:ℝ)) := by
  cases k with
  | zero => omega
  | succ b =>
    have hb : 0 < b := by omega
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    let D : ℝ := ((b:ℝ)+1)^(b+1)/(b:ℝ)^b
    have hD : 0 < D := by dsimp [D]; positivity
    have hform : D = ((b:ℝ)+1) * (1+1/(b:ℝ))^b := by
      have hbase : (1+1/(b:ℝ)) = ((b:ℝ)+1)/b := by field_simp
      rw [hbase, div_pow]
      dsimp [D]
      rw [pow_succ]
      ring
    have hx' : x < D := by simpa [hform] using hx
    apply approach_rate D (((b:ℝ)+2)*((b:ℝ)+1)) hD (by positivity) _ (fun n => by positivity) _ x hx'
    intro n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnp : 0 < (n:ℝ) := by positivity
    let C : ℝ := (Nat.choose ((b+1)*n) (n-1) : ℝ)
    have hcert : (n:ℝ)*((b:ℝ)+1)^((b+1)*n) ≤
        (((b:ℝ)+1)*n+1)*(b*n+1)*C*(b:ℝ)^(b*n) := by
      dsimp [C]; exact_mod_cast cert b n hb hn
    have hraw : D^n ≤ (((b:ℝ)+1)*n+1)*(b*n+1)*(C/n) := by
      dsimp [D]
      rw [div_pow, ← pow_mul, ← pow_mul]
      apply (div_le_iff₀ (pow_pos hb' _)).2
      have hz := (le_div_iff₀ hnp).2 (by simpa only [mul_comm (n:ℝ)] using hcert : ((b:ℝ)+1)^((b+1)*n)*n ≤ _)
      calc
        _ ≤ _ := hz
        _ = _ := by ring
    calc
      D^n ≤ _ := hraw
      _ ≤ ((((b:ℝ)+2)*n)*(((b:ℝ)+1)*n)) * (C/n) := by
        gcongr <;> first | positivity | linarith
      _ = _ := by ring

end BinomialGrowth


/-- Supermultiplicative counts of at most exponential growth have a growth
constant. Each finite block supplies a certified lower bound for it. Set
the zeroth count to one before applying this lemma. -/
theorem growth_of_blocks (f : ℕ → ℝ) (hpos : ∀ n, 0 < f n)
    (hmul : ∀ m n, f m * f n ≤ f (m+n))
    (K : ℝ) (hK : 1 ≤ K) (hub : ∀ n, f n ≤ K^n) :
    ∃ d : ℝ, Tendsto (fun n : ℕ => f n ^ (1 / (n : ℝ))) atTop (𝓝 d) ∧
      d ≤ K ∧ ∀ m : ℕ, 0 < m → f m ^ (1 / (m : ℝ)) ≤ d := by
  let u : ℕ → ℝ := fun n => -Real.log (f n)
  have hs : Subadditive u := by
    intro m n
    have ht := Real.log_le_log (mul_pos (hpos m) (hpos n)) (hmul m n)
    rw [Real.log_mul (hpos m).ne' (hpos n).ne'] at ht
    dsimp [u]
    linarith
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hb : BddBelow (range fun n : ℕ => u n / n) := by
    refine ⟨-Real.log K, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst n; simp [Real.log_nonneg hK]
    have hn' : (0:ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    apply (le_div_iff₀ hn').2
    have ht := Real.log_le_log (hpos n) (hub n)
    rw [Real.log_pow] at ht
    dsimp [u]
    linarith
  have heq (n : ℕ) : Real.exp (-(u n / n)) = f n ^ (1 / (n:ℝ)) := by
    rw [Real.rpow_def_of_pos (hpos n)]
    congr 1
    simp [u, div_eq_mul_inv]
  have hlim := (Real.continuous_exp.continuousAt.tendsto.comp (hs.tendsto_lim hb).neg)
  have hh : Tendsto (fun n : ℕ => f n ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp (-hs.lim))) := by
    exact hlim.congr (fun n => heq n)
  refine ⟨_, hh, le_of_tendsto hh ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    calc
      f n ^ (1 / (n : ℝ)) ≤ (K ^ n) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (hpos n).le (hub n) (by positivity)
      _ = K := by rw [← Real.rpow_natCast_mul hKpos.le]; field_simp <;> simp
  · intro m hm
    rw [← heq, Real.exp_le_exp]
    exact neg_le_neg (hs.lim_le_div hb hm.ne')

/-- The explicit rates of the bounded-list and distinct-slot tree
families have identical first-order growth in the number of colors. -/
theorem sibling_squeeze (d : ℕ → ℝ)
    (low : ∀ᶠ k : ℕ in atTop,
      k * (1 + 1 / ((k-1 : ℕ) : ℝ))^(k-1) ≤ d k)
    (high : ∀ᶠ k : ℕ in atTop,
      d k ≤ k * (1 + 1 / (k:ℝ))^(k+1)) :
    Tendsto (fun k : ℕ => d k / (k * Real.exp 1)) atTop (𝓝 1) := by
  have H := Real.tendsto_one_add_div_pow_exp (1:ℝ)
  have Hlow := H.comp (tendsto_sub_atTop_nat 1)
  have Hone : Tendsto (fun k : ℕ => 1 + 1 / (k:ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ => (1:ℝ)/(k:ℝ)) atTop (𝓝 0)))
  have Hhigh : Tendsto (fun k : ℕ => (1 + 1 / (k:ℝ))^(k+1)) atTop (𝓝 (Real.exp 1)) := by
    simpa [pow_succ] using H.mul Hone
  have hd : Tendsto (fun k : ℕ => d k / (k:ℝ)) atTop (𝓝 (Real.exp 1)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hlow Hhigh
    · filter_upwards [low, eventually_ge_atTop (1:ℕ)] with k hk hk'
      apply (le_div_iff₀ (by exact_mod_cast (by omega : 0 < k) : (0:ℝ) < k)).2
      simpa [Function.comp_def, mul_comm] using hk
    · filter_upwards [high, eventually_ge_atTop (1:ℕ)] with k hk hk'
      apply (div_le_iff₀ (by exact_mod_cast (by omega : 0 < k) : (0:ℝ) < k)).2
      simpa [mul_comm] using hk
  simpa [div_div, (Real.exp_pos 1).ne'] using hd.div_const (Real.exp 1)

/-- The one-color path gives positivity. Grafting the larger tree as a
child of the smaller tree's root proves the product bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k →
    (∀ n : ℕ, 0 < n → 0 < OMA.S_oeis_a255517.A n k) ∧
    ∀ m n : ℕ, 0 < m → 0 < n →
      OMA.S_oeis_a255517.A m k * OMA.S_oeis_a255517.A n k ≤
        OMA.S_oeis_a255517.A (m+n) k

/-- k distinguished child slots, each empty or occupied, produce rigid
trees if the occupied slots have different colors. -/
def H2 : Prop :=
  ∀ k n : ℕ, 2 ≤ k → 0 < n →
    (Nat.choose (k*n) (n-1) : ℝ) / n ≤ (OMA.S_oeis_a255517.A n k : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255517.main := by
  intro h1 h3
  have h2 (k n : ℕ) (hk : 0 < k) (_hn : 0 < n) := A255517.ParentEncoding.column_upper n k hk
  have h4 := BinomialGrowth.recover BinomialMode.lower_certificate
  let a := OMA.S_oeis_a255517.A
  let f (k n : ℕ) : ℝ := if n = 0 then 1 else (a n k : ℝ)
  let U (k : ℕ) : ℝ := (k:ℝ) * (1 + 1 / (k:ℝ))^(k+1)
  have hb (k : ℕ) (hk : 0 < k) :
      ∃ d : ℝ, Tendsto (fun n : ℕ => (a n k : ℝ) ^ (1 / (n:ℝ))) atTop (𝓝 d) ∧
        d ≤ U k ∧ ∀ m : ℕ, 0 < m → (a m k : ℝ) ^ (1 / (m:ℝ)) ≤ d := by
    obtain ⟨hpos, hmul⟩ := h1 k hk
    have hU : 1 ≤ U k := by
      apply one_le_mul_of_one_le_of_one_le
      · exact_mod_cast hk
      · apply one_le_pow₀; exact le_add_of_nonneg_right (by positivity)
    obtain ⟨d, hlim, hu, hlo⟩ := growth_of_blocks (f k) (fun n => by
      by_cases hn : n = 0
      · simp [f, hn]
      · simp [f, hn, a, hpos n (Nat.pos_of_ne_zero hn)])
      (fun m n => by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [f]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [f]
        simp only [f, if_neg hm.ne', if_neg hn.ne', if_neg (by omega : m+n ≠ 0)]
        exact_mod_cast hmul m n hm hn)
      (U k) hU (fun n => by
        by_cases hn : n = 0
        · simp [f, hn]
        · simpa [f, hn, a, U] using h2 k n hk (Nat.pos_of_ne_zero hn))
    refine ⟨d, hlim.congr' ?_, hu, fun m hm => ?_⟩
    · filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
      simp [f, hn]
    · simpa [f, hm.ne'] using hlo m hm
  classical
  let d : ℕ → ℝ := fun k => if h : 0 < k then (hb k h).choose else 0
  have spec (k : ℕ) (hk : 0 < k) := (hb k hk).choose_spec
  refine ⟨d, fun k hk => ?_, sibling_squeeze d ?_ ?_⟩
  · simpa [d, hk, a] using (spec k hk).1
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    have hk' : 0 < k := by omega
    by_contra! ht
    obtain ⟨m, hm, hx⟩ := h4 k hk (d k) ht
    have hle := Real.rpow_le_rpow (by positivity : 0 ≤ (Nat.choose (k*m) (m-1):ℝ)/m)
      (h3 k m hk hm) (by positivity : 0 ≤ 1/(m:ℝ))
    have hbound := (spec k hk').2.2 m hm
    exact (not_lt_of_ge (by simpa [d, hk', a] using hbound)) (hx.trans_le hle)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have hp : 0 < k := by omega
    simpa [d, hp, U] using (spec k hp).2.1

end OMA.R_oeis_a255517_R1
