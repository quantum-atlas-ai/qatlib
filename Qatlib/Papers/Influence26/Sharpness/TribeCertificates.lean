/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.TribeProbability
import Mathlib.Tactic

/-!
# Certificate costs on the two fibers of tribes

[Turturean2026], §9.1. The cost of an integral certificate from a satisfied block equals
its width. On the zero fiber every fractional certificate pays at least once per block.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open scoped Classical BigOperators

/-- Row cost for fractional certificate weights on pairs (block, position). -/
noncomputable def tribeRowCost {w m : ℕ} (a : Fin m → Fin w → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j

/-- A tribes fractional certificate covers every set of changed positions that changes the output. -/
def TribeRow {w m : ℕ} (x : TribeInput w m) (a : Fin m → Fin w → ℝ) : Prop :=
  (∀ i j, 0 ≤ a i j) ∧ ∀ y : TribeInput w m, (¬(HasTribe x ↔ HasTribe y)) →
    1 ≤ ∑ i, ∑ j, if x i j ≠ y i j then a i j else 0

/-- Each satisfied block gives an integral certificate of exactly w. -/
theorem tribes_positive_certificate {w m : ℕ} (x : TribeInput w m) (hx : HasTribe x) :
    ∃ a, TribeRow x a ∧ tribeRowCost a = w := by
  classical
  obtain ⟨t,ht⟩ := hx
  let a : Fin m → Fin w → ℝ := fun i _ => if i=t then 1 else 0
  have ha (i : Fin m) (j : Fin w) : 0 ≤ a i j := by dsimp [a]; split <;> norm_num
  refine ⟨a, ⟨ha,?_⟩,?_⟩
  · intro y hy
    have hn : y t ≠ positiveBlock w := by
      intro ht'
      exact hy ⟨fun _ => ⟨t,ht'⟩, fun _ => ⟨t,ht⟩⟩
    obtain ⟨j,hj⟩ : ∃ j, x t j ≠ y t j := by
      by_contra! he
      exact hn ((funext (fun j => (he j).symm)).trans ht)
    let f : Fin m → Fin w → ℝ := fun i j => if x i j ≠ y i j then a i j else 0
    have hf (i : Fin m) (j : Fin w) : 0 ≤ f i j := by
      change 0 ≤ (if x i j ≠ y i j then a i j else 0)
      split
      · exact ha i j
      · exact le_refl (0 : ℝ)
    calc
      1 = f t j := by simp [f,a,hj]
      _ ≤ ∑ k, f t k := Finset.single_le_sum (fun k _ => hf t k) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ k, f i k := Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg (fun j _ => hf i j)) (Finset.mem_univ t)
  · unfold tribeRowCost
    rw [Finset.sum_eq_single t]
    · simp [a]
    · intro i _ hi; simp [a,hi]
    · simp

/-- Every rejecting input has disjoint sensitive blocks, forcing total row cost at least m. -/
theorem tribes_rejecting_row_cost {w m : ℕ} (x : TribeInput w m) (hx : ¬HasTribe x)
    (a : Fin m → Fin w → ℝ) (ha : TribeRow x a) : (m:ℝ) ≤ tribeRowCost a := by
  classical
  have hblock (t : Fin m) : 1 ≤ ∑ j, a t j := by
    let y : TribeInput w m := Function.update x t (positiveBlock w)
    have hy : HasTribe y := ⟨t,by simp [y]⟩
    have hh := ha.2 y (by simp [hx,hy])
    rw [Finset.sum_eq_single t] at hh
    · refine hh.trans (Finset.sum_le_sum (fun j _ => ?_))
      split
      · exact le_rfl
      · exact ha.1 _ _
    · intro i _ hi; simp [y,Function.update_of_ne hi]
    · simp
  simpa [tribeRowCost] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hblock i)

/-- With 2k equiprobable block patterns and 2k blocks, the zero mass is between 1/4 and 1/2. -/
private theorem rejection_mass_even {k : ℕ} (hk : 0 < k) :
    1/4 ≤ (1 - 1/(2*(k:ℝ)))^(2*k) ∧ (1 - 1/(2*(k:ℝ)))^(2*k) < 1/2 := by
  let r : ℝ := 1 - 1/(2*(k:ℝ))
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn : (0:ℝ) < 2*k := by positivity
  have hr : 0 < r := by dsimp [r]; rw [sub_pos, div_lt_iff₀ hn]; linarith
  have hb := one_add_mul_sub_le_pow (show -1 ≤ r by linarith) k
  have he : 1 + (k:ℝ)*(r-1) = 1/2 := by dsimp [r]; field_simp; ring
  rw [he] at hb
  constructor
  · change _ ≤ r^(2*k)
    rw [show 2*k=k+k by omega, pow_add]
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) hb]
  · have hd : 0 < 2*(k:ℝ)-1 := by linarith
    let s : ℝ := 1 / (2*(k:ℝ)-1)
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hsB := one_add_mul_le_pow (show -2 ≤ s by linarith) (2*k)
    have hh : (2:ℝ) < 1 + (2*k : ℕ) * s := by
      push_cast; dsimp [s]
      rw [mul_one_div]
      have := (lt_div_iff₀ hd).mpr (show 1*(2*(k:ℝ)-1) < 2*k by linarith)
      linarith
    have heq : 1+s = 1/r := by dsimp [s,r]; field_simp; ring
    rw [heq,div_pow,one_pow] at hsB
    have hp := (lt_div_iff₀ (pow_pos hr (2*k))).mp (hh.trans_le hsB)
    change r^(2*k) < 1/2
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2)]
    linarith

/-- On balanced tribes (m=2^w) the zero mass is at least 1/4 and strictly below 1/2. -/
theorem balanced_tribes_zero_range {w : ℕ} (hw : 0<w) :
    let q := finiteMass (fun x : TribeInput w (2^w) => ¬HasTribe x)
    1/4 ≤ q ∧ q < 1/2 := by
  cases w with
  | zero => omega
  | succ k =>
    dsimp only
    rw [tribes_zero_probability, pow_succ, pow_succ]
    have h := rejection_mass_even (k := 2^k) (by positivity)
    push_cast at h
    simpa [mul_comm] using h

/-- When only the positive reciprocal certificate cost is retained, its factor 1/w gives
a lower bound 1/(2w) for the proposed two-sided expression. -/
theorem one_sided_tribes_lower {w : ℕ} (hw : 0<w) :
    let q := finiteMass (fun x : TribeInput w (2^w) => ¬HasTribe x)
    1/(2*(w:ℝ)) ≤ 4*((1-q)/w)*q := by
  obtain ⟨hq,hq'⟩ := balanced_tribes_zero_range hw
  dsimp only at *
  generalize finiteMass (fun x : TribeInput w (2^w) => ¬HasTribe x)=q at *
  have hwr : 0<(w:ℝ) := by positivity
  have hprod : (1/2:ℝ)*(1/4) ≤ (1-q)*q :=
    mul_le_mul (by linarith) hq (by norm_num) (by linarith)
  field_simp [ne_of_gt hwr]
  nlinarith

end Qatlib.Papers.Influence26.Sharpness
