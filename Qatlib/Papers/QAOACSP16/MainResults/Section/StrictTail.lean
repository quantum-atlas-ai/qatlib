/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The strict tail quoted in (6.1) and the weak tail at the mean

The strict version requires nonconstancy. The weak version also
applies to an active count that is constant on the conditional cube.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Entropy

open PredicateFour.CSPModel PredicateFour.Typicality Bonami
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V : Type} [Fintype V] [DecidableEq V]
variable {f : (V → Bool) → ℝ} {k : ℕ}

/-- Uniform probability as a normalized indicator sum. -/
theorem indicator (E : (V → Bool) → Prop) [DecidablePred E] :
    (uniformExpect fun x => if E x then 1 else 0) = eventMass uniformCube E := by
  rw [uniformExpect,eventMass,Finset.sum_filter,Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : E x <;> simp [h,uniformCube]

/-- Strict positive tail of a nonzero centered polynomial. -/
theorem positive (hf : ∀ T, k < T.card → Walsh.coeff f T = 0)
    (hc : uniformExpect f = 0) (hn : f ≠ fun _ => 0) :
    1/4 * Real.exp (-2*k) ≤ eventMass uniformCube (fun x => 0 < f x) := by
  have hm : 0 < moment f 2 := by
    apply pos (fun x => sq_nonneg (f x))
    intro h
    exact hn (funext fun x => sq_eq_zero_iff.mp (congrFun h x))
  let p (x : V → Bool) : ℝ := if 0 < f x then 1 else 0
  have he (x) : f x * p x = 1/2 * (|f x| + f x) := by
    unfold p
    split
    · next h => rw [abs_of_pos h]; ring
    · next h => rw [abs_of_nonpos (le_of_not_gt h)]; ring
  have hp : moment p 2 = eventMass uniformCube (fun x => 0 < f x) := by
    rw [← indicator,moment]
    exact congrArg uniformExpect (funext fun x => by unfold p; split <;> norm_num)
  have ht := cauchy f p
  simp only [he,uniformExpect_smul,uniformExpect_add,hc,add_zero,hp] at ht
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht,compare hf]

/-- Removing the constant coefficient does not raise the degree. -/
theorem centered (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) (a : ℝ) :
    ∀ T, k < T.card → Walsh.coeff (fun x => f x - a) T = 0 := by
  intro T ht
  have hn := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le k) ht)
  rw [Walsh.sub,hf T ht,Walsh.constant _ hn,sub_zero]

/-- Exact constant from the quoted Theorem 8. -/
theorem strict (hf : ∀ T, k < T.card → Walsh.coeff f T = 0)
    (hn : ∃ x y, f x ≠ f y) :
    1/4 * Real.exp (-2*k) ≤ eventMass uniformCube (fun x => uniformExpect f < f x) := by
  have hc : uniformExpect (fun x => f x - uniformExpect f) = 0 := by
    have h := Walsh.sub f (fun _ => uniformExpect f) ∅
    simpa only [Walsh.empty,uniformExpect_const,sub_self] using h
  have hz : (fun x => f x - uniformExpect f) ≠ fun _ => 0 := by
    intro h
    obtain ⟨x,y,hxy⟩ := hn
    exact hxy ((sub_eq_zero.mp (congrFun h x)).trans (sub_eq_zero.mp (congrFun h y)).symm)
  exact (positive (centered hf _) hc hz).trans
    (eventMass_mono _ _ _ fun _ h => sub_pos.mp h)

/-- A non-strict version requires no nonconstant hypothesis. -/
theorem weak (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) :
    1/4 * Real.exp (-2*k) ≤ eventMass uniformCube (fun x => uniformExpect f ≤ f x) := by
  by_cases hn : ∃ x y, f x ≠ f y
  · exact (strict hf hn).trans (eventMass_mono _ _ _ fun _ h => h.le)
  push Not at hn
  have he : f = fun _ => f (fun _ => false) := funext fun x => hn _ _
  rw [← indicator,he,uniformExpect_const]
  simp only [le_refl,ite_true,uniformExpect_const]
  linarith [Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-2:ℝ)*k ≤ 0)]

end Qatlib.Papers.QAOACSP16.MainResults.Entropy
