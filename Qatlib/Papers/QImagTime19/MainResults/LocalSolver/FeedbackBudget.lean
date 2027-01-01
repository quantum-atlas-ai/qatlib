/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FeedbackBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing a feedback radius and reconstruction tolerance

The implementation here allocates half the state-error budget to the
correlation tail and half to inaccuracies in the measured domain matrices.
All measurements refer to the state reached by the previous gates.
The choice of propagation weight distinguishes the two clustering
hypotheses. These are sufficient feedback budgets supplementing
Eqs. (32)–(35) of arXiv:1901.07653v3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

open LatticeSupport CorrelationStep

/-- Propagation weight when only the ideal Trotter states are known to cluster. -/
def feedbackWeight (τ : ℝ) (L : ℕ) :=
  ∑ i ∈ Finset.range L, (1 + 2 * Real.exp (2*|τ|))^i

/-- Smaller propagation weight when the actual pre-update states cluster. -/
def measuredWeight (τ : ℝ) (L : ℕ) :=
  ∑ i ∈ Finset.range L, (Real.exp (2*|τ|))^i

/-- A radius sufficient to allocate at most half the error to localization. -/
def feedbackRadius (C W ε : ℝ) := max 0 (2*C*Real.log (4*Real.sqrt 2*W/ε))

/-- Required accuracy of each local matrix in the full trace norm. -/
def feedbackTolerance (W ε : ℝ) := (ε/(4*W))^2 / Real.exp 1

/-- A nonempty experiment has positive ideal-input propagation weight. -/
theorem feedbackWeight_pos (τ : ℝ) {L : ℕ} (hL : 0 < L) : 0 < feedbackWeight τ L :=
  Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.mpr hL⟩

/-- A nonempty experiment has positive measured-input propagation weight. -/
theorem measuredWeight_pos (τ : ℝ) {L : ℕ} (hL : 0 < L) : 0 < measuredWeight τ L :=
  Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.mpr hL⟩

variable {C W ε : ℝ}

/-- The reconstruction tolerance is strictly positive for positive budgets. -/
theorem feedbackTolerance_pos (hW : 0 < W) (hε : 0 < ε) :
    0 < feedbackTolerance W ε := by unfold feedbackTolerance; positivity

/-- The sum of the propagated correlation and readout errors is at most
the target tolerance. Clipping at zero is valid for loose budgets. -/
theorem feedback_budget (hW : 0 < W) (hC : 0 < C) (hε : 0 < ε) :
    (2 * Real.sqrt 2 * Real.exp (-feedbackRadius C W ε / (2*C)) +
      2 * Real.sqrt (Real.exp 1 * feedbackTolerance W ε)) * W ≤ ε := by
  have ha : 0 < 4*Real.sqrt 2*W/ε := by positivity
  have hb : -feedbackRadius C W ε / (2*C) ≤ -Real.log (4*Real.sqrt 2*W/ε) := by
    rw [div_le_iff₀ (by positivity : 0 < 2*C), neg_mul, neg_le_neg_iff, mul_comm]
    exact le_max_right _ _
  have hx := Real.exp_le_exp.mpr hb
  rw [Real.exp_neg, Real.exp_log ha] at hx
  have hs : Real.sqrt (Real.exp 1 * feedbackTolerance W ε) = ε/(4*W) := by
    rw [feedbackTolerance, mul_div_cancel₀ _ (Real.exp_pos _).ne',
      Real.sqrt_sq (by positivity)]
  rw [hs]
  calc
    _ ≤ (2 * Real.sqrt 2 * (4*Real.sqrt 2*W/ε)⁻¹ + 2*(ε/(4*W))) * W := by gcongr
    _ = ε := by field_simp; ring

variable {N d m L : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {τ : ℝ} {ψ : State (Bits N)}

/-- A prescribed final accuracy with feedback. Correlations are required
only along the ideal trajectory. The reconstruction error is tested on
the state actually prepared at each step. -/
theorem feedback_target (hL : 0 < L) (hC : 0 < C) (hε : 0 < ε)
    (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1/2)
    (hc : ∀ s < L, Clustering p C (trotterSeq H τ ψ s))
    (read : Reconstruction (regions p S (feedbackRadius C (feedbackWeight τ L) ε))) :
    let W := feedbackWeight τ L
    let T := regions p S (feedbackRadius C W ε)
    let Φ := feedback T (terms T H) τ ψ read
    (∀ s < L, traceDist (read s (marginal (T s) (Φ s))) (marginal (T s) (Φ s)) ≤
      feedbackTolerance W ε) →
    ‖trotterSeq H τ ψ L - Φ L‖ ≤ ε := by
  intro W T Φ hr
  have hv : 0 ≤ feedbackRadius C W ε := le_max_left _ _
  have h := feedback_of_ideal (η := feedbackTolerance W ε) L hs hH hψ ht hv hc read hr L le_rfl
  exact h.trans (feedback_budget (feedbackWeight_pos τ hL) hC hε)

/-- With clustering on the actual inputs the same accuracy follows
from the smaller geometric weight. -/
theorem measured_target (hL : 0 < L) (hC : 0 < C) (hε : 0 < ε)
    (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1/2)
    (read : Reconstruction (regions p S (feedbackRadius C (measuredWeight τ L) ε))) :
    let W := measuredWeight τ L
    let T := regions p S (feedbackRadius C W ε)
    let Φ := feedback T (terms T H) τ ψ read
    (∀ s < L, Clustering p C (Φ s)) →
    (∀ s < L, traceDist (read s (marginal (T s) (Φ s))) (marginal (T s) (Φ s)) ≤
      feedbackTolerance W ε) →
    ‖trotterSeq H τ ψ L - Φ L‖ ≤ ε := by
  intro W T Φ hc hr
  have hv : 0 ≤ feedbackRadius C W ε := le_max_left _ _
  have h := feedback_trajectory (C := C) (η := feedbackTolerance W ε)
    L hs hH hψ ht hv read hc hr L le_rfl
  exact h.trans (feedback_budget (measuredWeight_pos τ hL) hC hε)

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
