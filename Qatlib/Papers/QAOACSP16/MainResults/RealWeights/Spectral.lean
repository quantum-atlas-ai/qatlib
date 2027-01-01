/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.ProductState
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.PeakBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The genuine lowest-eigenvalue event under the original product law

The spectral minimum varies continuously with all coefficients.
A positive conditional chance of a sufficiently low product
state witnesses the corresponding event for the true operator.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian

open MeasureTheory Grid Pauli Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
open scoped Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {m k d : ℕ} {a B : ℝ}
variable (H : Hamiltonian V m)

/-- Continuity of the lower edge includes operators with degenerate
ground eigenspaces. -/
theorem continuous (B : ℝ) :
    Continuous (fun w : Fin m → Input B => ground (H.operator (fun i => (w i).val))) := by
  have hx : Continuous (fun w : Fin m → Input B => H.operator (fun i => (w i).val)) := by
    unfold operator
    fun_prop
  have ho := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin 2)).toAlgEquiv.toLinearMap
    |>.continuous_of_finiteDimensional |>.comp hx
  exact (peak_continuous.comp ho.neg).neg

/-- A successful experiment supplies a variational witness on
the matrix with the original coefficients. -/
theorem of_success (w : Fin m → Input B)
    (q : Fin m → Code (Budget.cells (2*k) d B (Pauli.floor k a))
      (bits m (Budget.cells (2*k) d B (Pauli.floor k a))))
    (hs : 3/4 ≤ H.success k d a B w q) :
    ground (H.operator (fun i => (w i).val)) ≤ -Budget.margin (2*k) d m B (Pauli.floor k a) := by
  by_contra! he
  have hz (x) : ¬ H.energy (fun i => (w i).val) x ≤
      -Budget.margin (2*k) d m B (Pauli.floor k a) :=
    fun hx => he.not_ge ((H.ground_upper _ x).trans hx)
  simp only [success,FinDist.probEvent,hz,Finset.filter_false,Finset.sum_empty,
    Greedy.Avg.constant] at hs
  norm_num at hs

/-- Corollary 7 under arbitrary independent real coefficient laws.
The measurable event concerns the original spectral minimum.
The finite parameter regime is explicit in the probability bound. -/
theorem minimum (M : Fin m → Measure (Input B)) [∀ i, IsProbabilityMeasure (M i)]
    (ha : 0 < a) (hB : 0 < B) (ha' : ∀ i, ∀ᵐ w ∂M i, a ≤ |w.val|)
    (hc : ∀ i, ∫ w, w.val ∂M i = 0) (hw : ∀ i, (sites (H.symbol i)).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ sites (H.symbol i)).card ≤ d)
    (hm : 0 < m) (hk : 0 < k) (hd' : 0 < d) :
    let v := Pauli.floor k a
    let E := {w : Fin m → Input B | ground (H.operator (fun i => (w i).val)) ≤
      -Budget.margin (2*k) d m B v}
    MeasurableSet E ∧ 1 - Budget.loss (2*k) d m B v ≤ (Measure.pi M).real E := by
  intro v E
  refine ⟨measurableSet_le (H.continuous B).measurable measurable_const,?_⟩
  obtain ⟨G,_,hμ,hg⟩ := H.product_state M ha hB ha' hc hw hd hm hk hd'
  refine hμ.trans (measureReal_mono ?_)
  intro w hw
  let N := Budget.cells (2*k) d B v
  choose q hq using fun i => encodable hB (Budget.cells_pos (2*k) d B v) (bits m N) (w i)
  exact H.of_success w q (hg w hw q hq)

/-- The coefficient of m/√d is positive and depends only on
locality and the two magnitude bounds. -/
theorem margin_eq (k d m : ℕ) (ha : 0 < a) (hB : 0 < B) :
    0 < Pauli.factor k a B / 2 ∧
    Budget.margin (2*k) d m B (Pauli.floor k a) = Pauli.factor k a B / 2 * m / Real.sqrt d := by
  refine ⟨half_pos (factor_pos k ha hB),?_⟩
  unfold Budget.margin Budget.strength Budget.normalized Pauli.factor Pauli.level
  ring

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian
