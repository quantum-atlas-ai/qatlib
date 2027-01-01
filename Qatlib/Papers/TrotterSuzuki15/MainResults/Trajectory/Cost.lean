/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit complexity constants for the actual one-mode pulse schedule
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


open SourceTermCount

/-- The fixed-order shape printed in Eq. (15). -/
def shape (p : ℕ) (M t ε : ℝ) :=
  (5:ℝ)^(2*p) * (M/ε)^(1/(2*(p:ℝ))) * t^(1+1/(2*(p:ℝ)))

/-- A scalar comparison for the actual input constants. It keeps
both the source order and the original time and accuracy parameters. -/
theorem pre_count {p : ℕ} (hp : 0 < p) {M t ε : ℝ}
    (hm : 1 ≤ M) (ht : 0 ≤ t) (hε : 0 < ε) :
    sourceSegmentReal p 2 2 (M+3) t ε ≤ 32 * sourceSegmentReal p 1 1 M t ε := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hm0 : 0 ≤ M := by linarith
  let a := 1/(2*(p:ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : (2:ℝ)^(1+1/(p:ℝ)) ≤ 4 := by
    have h2 : 1+1/(p:ℝ) ≤ 2 := by
      linarith [(div_le_one₀ (by positivity : 0 < (p:ℝ))).mpr hp']
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h2).trans_eq
      (by norm_num)
  have hy : (M+3)^a ≤ 4*M^a := by
    have h4 : (4:ℝ)^a ≤ 4 := by
      have ha1 : a ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) ha1
    calc
      _ ≤ (4*M)^a := Real.rpow_le_rpow (by positivity) (by linarith) ha
      _ ≤ _ := by rw [Real.mul_rpow (by norm_num) hm0]; gcongr
  unfold sourceSegmentReal
  rw [Real.one_rpow]
  calc
    _ ≤ (5:ℝ)^(p+2) * 4 * 2 * (4*M^a) * t^(1+a) / ε^a := by
      gcongr
    _ = _ := by unfold a; ring

/-- Comparison of the rounded physical word length with a scalar
one-term ledger at the same integer order. -/
theorem count_compare {p : ℕ} (hp : 0 < p) {M t ε : ℝ}
    (hm : 1 ≤ M) (ht : 0 ≤ t) (hε : 0 < ε) :
    sourceNumTerms p 2 2 (M+3) t ε ≤ 64 * sourceNumTerms p 1 1 M t ε := by
  have h : sourceSegments p 2 2 (M+3) t ε ≤ 32 * sourceSegments p 1 1 M t ε := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (pre_count hp hm ht hε).trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  have h' : (sourceSegments p 2 2 (M+3) t ε:ℝ) ≤ 32 * (sourceSegments p 1 1 M t ε:ℝ) :=
    by exact_mod_cast h
  unfold sourceNumTerms sourceMacroCount
  refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq ?_
  ring

/-- Eq. (15) with an explicit universal multiplier and one block
of rounding, directly for the list used by the simulation. -/
theorem count_shape {p : ℕ} (hp : 0 < p) {M t ε : ℝ}
    (hm : 1 ≤ M) (ht : 0 ≤ t) (hε : 0 < ε) :
    sourceNumTerms p 2 2 (M+3) t ε ≤ 640 * shape p M t ε + sourceMacroCount 2 p := by
  have hm0 : 0 ≤ M := by linarith
  have h0 : 0 ≤ sourceSegmentReal p 2 2 (M+3) t ε := by
    unfold sourceSegmentReal
    positivity
  have hh := sourceSegmentReal_mul_macro hp (L := 1) (β := 1) (y := M) (t := t) (ε := ε)
    (by norm_num) (by norm_num)
  have he : eq5Bound p 1 1 M t ε = shape p M t ε := by
    rw [eq5Bound,Real.one_rpow,shape,Real.div_rpow hm0 hε.le]
    ring
  rw [he] at hh
  have hceil : (sourceSegments p 2 2 (M+3) t ε : ℝ) ≤ 32 * sourceSegmentReal p 1 1 M t ε + 1 :=
    (Nat.ceil_lt_add_one h0).le.trans (by gcongr; exact pre_count hp hm ht hε)
  unfold sourceNumTerms
  have hN : 0 ≤ sourceMacroCount 2 p := by unfold sourceMacroCount; positivity
  refine (mul_le_mul_of_nonneg_right hceil hN).trans_eq ?_
  rw [show sourceMacroCount 2 p = 2*sourceMacroCount 1 p by unfold sourceMacroCount; ring]
  linarith only [hh]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
