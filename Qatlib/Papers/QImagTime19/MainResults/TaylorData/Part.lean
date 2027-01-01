/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorData.Embedding
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Identify the actual polynomial subproblem and control its matrix error
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TaylorData

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (clusters depth)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (mask sites part acquire)
open Qatlib.Papers.QImagTime19.MainResults.PolynomialPath (path selected Regular)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition transitions)

variable {N m n k r q l L b h : ℕ} {S T : Finset (Fin N)} {B : Finset (Fin m)}
    {F : Fin m → Finset (Fin N)} {A K : Filters F} {a : Fin N → State Bool} {β τ δ : ℝ}

variable [NeZero m]
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
  (Label test moments on_state recovery)

private theorem moments_value (ha : ∀ i, ‖a i‖ = 1)
    (hu : Regular (selected (embedded K) B)) (S : Finset (Fin N)) (L : ℕ) :
    (WindowWork.table a (mask K B) L (ClusterData.observed F S B)).value =
      moments S (marginal S (path (selected (embedded K) B) (tensor a) L)) := by
  let T := sites F S B
  funext u
  have h := ClusterData.observed F S B
  have hn := PolynomialPath.readout hu (tensor_unit ha) L (lift (splitSites S) (test S u))
  have hv := WindowData.local_ratio (lifted K S B) (WindowData.split_seed T a)
    L (WindowData.place h (test S u)) hn.1
  rw [WindowData.place_eq] at hv
  simp only [WindowWork.table,Resource.DenseElimination.Run.bind,Resource.DenseElimination.tabulate,
    WindowWork.iterate_value,Resource.DenseInputs.words_value,WindowWork.quadratic_value,on_state]
  have he := hv.2.trans hn.2
  simp only [CutContraction.pairSum_eq] at he
  exact he

theorem part_value (ha : ∀ i, ‖a i‖ = 1)
    (hu : Regular (selected (embedded K) B)) (S : Finset (Fin N)) (L : ℕ) :
    (part S a K L B).value = marginal S (path (selected (embedded K) B) (tensor a) L) := by
  simp only [part,WindowWork.matrix,Resource.DenseElimination.Run.bind,Resource.DenseInputs.words_value,
    moments_value ha hu,Resource.DenseInputs.read_value,recovery]

/-- The charged matrix entries are the same ones controlled by the
trajectory estimate. This comparison uses an unnormalized numerical
solver with its own nonzero denominator for each partial problem. -/
theorem part_error (hn : 0 < n) (hβ : |β| ≤ 1) (ht : |β/n| ≤ 1/2)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hK : ∀ i, ‖filterTable A (β/n) i - K i‖ ≤ |β/n|/2^b)
    (hb : 1 ≤ b) (ha : ∀ i, ‖a i‖ = 1) (hL : L ≤ n*m) (hc : B.card ≤ h)
    (S : Finset (Fin N)) :
    traceDist (part S a (filterTable A (β/n)) L B).value (part S a K L B).value ≤
      2^(3+5*h) / 2^b := by
  have hu := PolynomialPath.valid (embedded_norm hA) ht (full hK) (PolynomialPath.small ht hb) B
  rw [ClusterData.part_value _ ha,part_value ha hu]
  exact PolynomialPath.marginal_error hn hβ ht (embedded_norm hA) (full hK) hb
    (tensor_unit ha) hL hc S

end Qatlib.Papers.QImagTime19.MainResults.TaylorData
