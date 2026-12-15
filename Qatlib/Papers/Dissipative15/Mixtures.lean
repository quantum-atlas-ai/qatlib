/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Dissipative15.Dilation
public import Qatlib.Papers.Dissipative15.Truncation
import Mathlib.Tactic.NoncommRing
import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Convex simulation of finite dissipative channels

Classical sampling of a finite family of dilated channels implements their convex mixture.
Positivity of the weighted Choi matrix and trace preservation hold for probability weights.
The branchwise operator discrepancies give a weighted trace-norm error for the implemented
mixture, with the same bound in operator norm. A finite signed reconstruction
also combines the truncation and implementation errors and counts the operations
in the words used to compute it.

[DiCandiaEtAl2015]
-/

namespace Qatlib.Papers.Dissipative15.Mixtures

open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Papers.Dissipative15.Dilation
open Qatlib.Concepts.MixedFidelity.FidelityMetric

variable {I A O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]

/-- Randomly choosing a channel with probability weights defines a new quantum channel. -/
noncomputable def convexChannel (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (T : K → CPTPMap I O ℂ) : CPTPMap I O ℂ where
  toLinearMap := ∑ k, (p k : ℂ) • (T k).map
  cp := by
    apply (MatrixMap.choi_PSD_iff_CP_map _).2
    change ((MatrixMap.choi_equiv : MatrixMap I O ℂ ≃ₗ[ℂ] _) _).PosSemidef
    rw [map_sum]
    simp only [map_smul, MatrixMap.choi_equiv_apply]
    exact Matrix.posSemidef_sum Finset.univ
      (fun k _ => (T k).choi_PSD_of_CPTP.smul (by exact_mod_cast hp k))
  TP := by
    intro X
    have ht (k : K) : Matrix.trace ((T k).map X) = Matrix.trace X := (T k).TP X
    change Matrix.trace ((∑ k, (p k : ℂ) • (T k).map) X) = Matrix.trace X
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, ht]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]

/-- The mixture acts on an operator as the weighted sum of the individual channel outputs. -/
theorem convex_channel_apply (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (T : K → CPTPMap I O ℂ) (X : Matrix I I ℂ) :
    (convexChannel p hp hsum T).map X = ∑ k, (p k : ℂ) • (T k).map X := by
  change ((∑ k, (p k : ℂ) • (T k).map) X) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

/-- A convex combination of completely positive trace-preserving channels is CPTP. -/
theorem convex_channel_cptp (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (T : K → CPTPMap I O ℂ) :
    (convexChannel p hp hsum T).map.IsCompletelyPositive ∧
      (convexChannel p hp hsum T).map.IsTracePreserving :=
  ⟨(convexChannel p hp hsum T).cp, (convexChannel p hp hsum T).TP⟩

variable [DecidableEq O]

/-- The trace error of a mixture is at most the probability-weighted branch errors. -/
theorem convex_channel_trace_error (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (T S : K → CPTPMap I O ℂ) (X : Matrix I I ℂ) :
    ((convexChannel p hp hsum T).map X - (convexChannel p hp hsum S).map X).traceNorm ≤
      ∑ k, p k * ((T k).map X - (S k).map X).traceNorm := by
  rw [convex_channel_apply, convex_channel_apply, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact traceNorm_weighted_sum_le p hp _

variable [Fintype A] [DecidableEq A]

/-- Replacing each dilation unitary by an approximate unitary produces at most the
weighted sum of the joint operator errors, in the output trace norm. -/
theorem convex_dilation_trace_error (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (σ : K → MState A) (R : CPTPMap (I × A) O ℂ)
    (U V : K → Matrix.unitaryGroup (I × A) ℂ) (X : Matrix I I ℂ) :
    ((convexChannel p hp hsum (fun k => reducedUnitary (σ k) R (U k))).map X -
      (convexChannel p hp hsum (fun k => reducedUnitary (σ k) R (V k))).map X).traceNorm ≤
      ∑ k, p k * (2 * ‖(U k).val - (V k).val‖ * X.traceNorm) := by
  refine (convex_channel_trace_error p hp hsum _ _ X).trans ?_
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (reduced_unitary_trace_error (σ k) R (U k) (V k) X) (hp k)

/-- The branchwise approximation guarantee also controls the output operator norm. -/
theorem convex_dilation_operator_error (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (σ : K → MState A) (R : CPTPMap (I × A) O ℂ)
    (U V : K → Matrix.unitaryGroup (I × A) ℂ) (X : Matrix I I ℂ) :
    ‖(convexChannel p hp hsum (fun k => reducedUnitary (σ k) R (U k))).map X -
      (convexChannel p hp hsum (fun k => reducedUnitary (σ k) R (V k))).map X‖ ≤
      ∑ k, p k * (2 * ‖(U k).val - (V k).val‖ * X.traceNorm) :=
  (operator_norm_le_trace_norm _).trans (convex_dilation_trace_error p hp hsum σ R U V X)

/-- A primitive in a finite unitary simulation word, charged either as a
coherent evolution query or as a gate on the system and its ancilla. -/
inductive PrimitiveKind where
  | evolution
  | gate
  deriving DecidableEq

/-- One operation with its ideal and implemented unitary on the same registers. -/
structure DilationStep (J : Type*) [Fintype J] [DecidableEq J] where
  kind : PrimitiveKind
  ideal : Matrix.unitaryGroup J ℂ
  implemented : Matrix.unitaryGroup J ℂ

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The operator error of one implemented operation. -/
noncomputable def DilationStep.error (s : DilationStep J) : ℝ :=
  ‖s.ideal.val - s.implemented.val‖

/-- The ideal and implemented unitary words differ by at most the sum of the
operator errors of their individual operations. -/
theorem dilation_word_error (steps : List (DilationStep J)) :
    ‖((steps.map DilationStep.ideal).prod).val -
      ((steps.map DilationStep.implemented).prod).val‖ ≤
      (steps.map DilationStep.error).sum := by
  induction steps with
  | nil => simp
  | cons s steps ih =>
    let U := (steps.map DilationStep.ideal).prod
    let V := (steps.map DilationStep.implemented).prod
    change ‖s.ideal.val * U.val - s.implemented.val * V.val‖ ≤
      s.error + (steps.map DilationStep.error).sum
    rw [show s.ideal.val * U.val - s.implemented.val * V.val =
      (s.ideal.val - s.implemented.val) * U.val + s.implemented.val * (U.val - V.val)
      by noncomm_ring]
    have hU := l2_norm_unitary_le_one U.property
    have hV := l2_norm_unitary_le_one s.implemented.property
    calc
      _ ≤ ‖(s.ideal.val - s.implemented.val) * U.val‖ +
          ‖s.implemented.val * (U.val - V.val)‖ := norm_add_le _ _
      _ ≤ ‖s.ideal.val - s.implemented.val‖ * ‖U.val‖ +
          ‖s.implemented.val‖ * ‖U.val - V.val‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ s.error + (steps.map DilationStep.error).sum := by
        apply add_le_add
        · exact mul_le_of_le_one_right (norm_nonneg _) hU
        · exact (mul_le_of_le_one_left (norm_nonneg _) hV).trans ih

/-- A finite weighted reconstruction with exact or implemented dilation words.
Weights can be signed, as in a truncated dissipative expansion. -/
noncomputable def reconstruct (w : K → ℝ) (σ : K → MState A)
    (R : CPTPMap (I × A) O ℂ) (words : K → List (DilationStep (I × A)))
    (select : DilationStep (I × A) → Matrix.unitaryGroup (I × A) ℂ)
    (X : Matrix I I ℂ) : Matrix O O ℂ :=
  ∑ k, (w k : ℂ) • (reducedUnitary (σ k) R ((words k).map select).prod).map X

/-- Count calls of a given kind over all scheduled branches, once per word
occurrence. The same words determine the reconstruction. -/
def primitiveCount (words : K → List (DilationStep J)) (kind : PrimitiveKind) : ℕ :=
  ∑ k, ((words k).filter fun s => decide (s.kind = kind)).length

/-- The primitive ledger accounts for every executed operation. -/
theorem primitive_counts_add (words : K → List (DilationStep J)) :
    primitiveCount words .evolution + primitiveCount words .gate = ∑ k, (words k).length := by
  rw [primitiveCount, primitiveCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  induction words k with
  | nil => rfl
  | cons s ss ih => cases h : s.kind <;> simp [h, ← ih] <;> omega

/-- Implementing the same signed reconstruction with approximate dilations
adds at most the absolute-weighted sum of the branch operator errors. -/
theorem reconstruction_trace_error (w : K → ℝ) (σ : K → MState A)
    (R : CPTPMap (I × A) O ℂ) (words : K → List (DilationStep (I × A)))
    (X : Matrix I I ℂ) :
    (reconstruct w σ R words DilationStep.ideal X -
      reconstruct w σ R words DilationStep.implemented X).traceNorm ≤
    ∑ k, |w k| * (2 * ((words k).map DilationStep.error).sum * X.traceNorm) := by
  let difference (k : K) :=
    (reducedUnitary (σ k) R ((words k).map DilationStep.ideal).prod).map X -
    (reducedUnitary (σ k) R ((words k).map DilationStep.implemented).prod).map X
  rw [reconstruct, reconstruct, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ k, ((w k : ℂ) • difference k).traceNorm := by
      simpa only [difference, Complex.ofReal_one, one_smul, one_mul] using
        traceNorm_weighted_sum_le (fun _ : K => (1 : ℝ)) (fun _ => zero_le_one)
          (fun k => (w k : ℂ) • difference k)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (reduced_unitary_trace_error (σ k) R _ _ X).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (dilation_word_error (words k)) (by norm_num))
          (Matrix.traceNorm_nonneg X))

/-- The finite simulator combines the Volterra tail, the error of the ideal
weighted reconstruction of the truncation, and the error of executing its
unitary words. Evolution queries and gates are counted on those same words.
The trajectory recurrence and reconstruction accuracy are supplied as premises. -/
theorem finite_simulation_error_and_cost (w : K → ℝ) (σ : K → MState A)
    (R : CPTPMap (I × A) O ℂ) (words : K → List (DilationStep (I × A)))
    (X : Matrix I I ℂ) (target : ℝ → Matrix O O ℂ)
    (partialSum : ℕ → ℝ → Matrix O O ℂ) (M T t : ℝ) (hM : 0 ≤ M)
    (ht : t ∈ Set.Icc 0 T) (n : ℕ) (ε : ℝ)
    (hint : ∀ k s, s ∈ Set.Icc 0 T →
      IntervalIntegrable (fun x => (target x - partialSum k x).traceNorm / 2)
        MeasureTheory.volume 0 s)
    (hbase : ∀ s ∈ Set.Icc 0 T, (target s - partialSum 0 s).traceNorm / 2 ≤ M * s / 2)
    (hstep : ∀ k s, s ∈ Set.Icc 0 T → (target s - partialSum (k + 1) s).traceNorm / 2 ≤
      ∫ x in (0 : ℝ)..s, M * ((target x - partialSum k x).traceNorm / 2))
    (hreconstruct : (partialSum n t - reconstruct w σ R words DilationStep.ideal X).traceNorm ≤ ε) :
    (target t - reconstruct w σ R words DilationStep.implemented X).traceNorm ≤
        (M * t) ^ (n + 1) / ((n + 1).factorial : ℝ) + ε +
          ∑ k, |w k| * (2 * ((words k).map DilationStep.error).sum * X.traceNorm) ∧
      primitiveCount words .evolution + primitiveCount words .gate = ∑ k, (words k).length := by
  have htail := Truncation.volterra_factorial_remainder M T hM
    (fun k s => (target s - partialSum k s).traceNorm / 2) hint hbase hstep n t ht
  have htail' : (target t - partialSum n t).traceNorm ≤
      (M * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp
    rw [div_div, mul_comm ((n + 1).factorial : ℝ) 2]
    exact htail
  refine ⟨?_, primitive_counts_add words⟩
  let ideal := reconstruct w σ R words DilationStep.ideal X
  let actual := reconstruct w σ R words DilationStep.implemented X
  rw [show target t - actual =
      ((target t - partialSum n t) + (partialSum n t - ideal)) + (ideal - actual) by abel]
  exact (Matrix.traceNorm_add_le _ _).trans
    (add_le_add ((Matrix.traceNorm_add_le _ _).trans (add_le_add htail' hreconstruct))
      (reconstruction_trace_error w σ R words X))

end Qatlib.Papers.Dissipative15.Mixtures
