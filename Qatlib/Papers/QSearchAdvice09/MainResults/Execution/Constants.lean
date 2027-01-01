/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Singleton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Restoring the printed lower-bound constant

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ENNReal Topology
open Filter


variable {O : Fin n → Operator d}

/-- Conversion of the stronger subset bound to the literal arcsine
constant of Proposition 2.3. No optimization of a rounded decimal is used. -/
theorem constants (m : ℕ) (hm : 0<m) :
    0.206 / Real.arcsin (1 / Real.sqrt (m:ℝ)) ≤ 0.206 * Real.sqrt (m:ℝ) ∧
    0.206 * Real.sqrt (m:ℝ) - 0.206 ≤ Real.sqrt (m-1:ℕ)/2 := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < Real.sqrt (m:ℝ) := by positivity
  have hr : 1 ≤ Real.sqrt (m:ℝ) := Real.one_le_sqrt.mpr hh
  have hi : 1 / Real.sqrt (m:ℝ) ≤ 1 := (div_le_one hp).mpr hr
  have hl : 0 < 1 / Real.sqrt (m:ℝ) := by positivity
  have ha := Real.sin_le (Real.arcsin_pos.mpr hl).le
  rw [Real.sin_arcsin (by linarith) hi] at ha
  constructor
  · calc
      _ ≤ 0.206 / (1 / Real.sqrt (m:ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) hl ha
      _ = _ := by rw [div_div_eq_mul_div,div_one]
  · have h : (Real.sqrt (m-1:ℕ))^2 = (m:ℝ)-1 := by
      rw [Real.sq_sqrt (by positivity),Nat.cast_sub hm,Nat.cast_one]
    have hs := Real.sqrt_nonneg ((m-1:ℕ):ℝ)
    have hd : Real.sqrt (m:ℝ) ≤ Real.sqrt (m-1:ℕ)+1 := by
      nlinarith only [h,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),hs,hp]
    linarith only [hd,hs]

/-- The first inequality in Proposition 2.3 on the actual infinite machine. -/
theorem worst (hn : 2 ≤ n) (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ)
    (hf : OneCall O) (a : Search O) (T : ℝ)
    (hT : 0 ≤ T) (hc : ∀ x, expense a x ≤ ENNReal.ofReal T) :
    0.206 / Real.arcsin (1 / Real.sqrt (n:ℝ)) - 0.316 ≤ T ∧
    0.206 * Real.sqrt (n:ℝ) - 1 ≤ T := by
  have h0 : 0 < n := by omega
  have h := subset univ ho hf a (T := fun _ => T) (fun _ => hT) (fun x _ => hc x)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_assoc] at h
  have hb := le_of_mul_le_mul_left h (Nat.cast_pos.mpr h0)
  obtain ⟨hc₁,hc₂⟩ := constants n h0
  constructor <;> linarith

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
