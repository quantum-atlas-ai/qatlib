/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Approximation

@[expose] public section

/-!
# Error from changing the controls of a full amplified segment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError

private theorem reverse_error (S T : Module.End ℂ (Operator D)) {b : ℝ} (hb : 0 ≤ b)
    (h : finiteDiamondNorm (S-T) ≤ ENNReal.ofReal b) :
    finiteDiamondNorm (T-S) ≤ ENNReal.ofReal b := by
  rw [finiteDiamondNorm_le_iff_uniform _ _ _ _ hb] at h ⊢
  intro n X
  have hx := h n X
  rw [diamond_tensorLeft_map_sub] at hx ⊢
  rw [← neg_sub (tensorLeft S X),Matrix.traceNorm_neg]
  exact hx

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- Diamond distance between the two actual amplified channels on the
system. The reference dimension, input and number of jumps are free.
A single tail estimate suffices for the whole compressed construction. -/
theorem stability (hp : 0 < R.weight) (hc : R.coeff z.1 z.2 = 1)
    (hw : R.weight^r ≤ 4) (hη : 0 ≤ η) (ht : tail z (law R) r h ≤ η^2)
    {b : ℝ} (hb : ‖errorGram R.op r‖ ≤ b) (hu : b+4*η ≤ 1) :
    finiteDiamondNorm ((channel R z hc h hw).map - (simulated R z.1 z.2 hp hw).map) ≤
      ENNReal.ofReal (6*b+16*η) := by
  have hb' := (norm_nonneg _).trans hb
  have ha := channel_error R z hc hw hη ht hb
  have hc' := reverse_error _ _ (by positivity) (simulated_error R z.1 z.2 hp hw hb)
  refine (diamond_triangle _ _ _ (by positivity) (by positivity)
    ha hc').trans (ENNReal.ofReal_le_ofReal ?_)
  have h₀ : b ≤ 1 := by linarith only [hu,hη]
  have h₁ := mul_le_mul_of_nonneg_right (add_le_add_right hu 2)
    (show 0 ≤ b+4*η by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add_right h₀ 2) hb'
  linarith only [h₁,h₂]

/-- The low-weight channel differs from the full repeated short steps
after both reflections by at most six over the step count plus sixteen
times the amplitude tolerance. -/
theorem compare_segment (L : Lists D m q) (ht : 0 ≤ t) (hr : 0 < r)
    (hs : r*(t*L.scale) ≤ Real.log 2) (hη : 0 < η) (hu : 1/(r:ℝ)+4*η ≤ 1) :
    finiteDiamondNorm ((short L ht hs η).map -
      (segment L ht (L.short_weight ht r hs)).map) ≤
      ENNReal.ofReal (6/(r:ℝ)+16*η) := by
  have hd := (L.spec.product_defect ht r).trans (small_geometric L ht hr hs)
  rw [← L.rows_eq t] at hd
  rw [show 6/(r:ℝ) = 6*(1/(r:ℝ)) by ring]
  exact stability (L.rows t) (bypass m q) (L.weight_pos ht) (identity_branch L t)
    (L.short_weight ht r hs) hη.le (discarded L ht hs hη) hd hu

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
