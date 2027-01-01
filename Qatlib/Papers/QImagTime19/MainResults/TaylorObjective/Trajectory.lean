/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorObjective.Step
public import Qatlib.Papers.QImagTime19.MainResults.ClusterProgram.Pulse

@[expose] public section

/-!
# Finite scalar input preparation and optimization at each chronological position
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TaylorObjective

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowProgram (rightStar scalarCost)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (acquire cost)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone (gates)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {N d m n k r q l L : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {p : Fin N ↪ (Fin d → ℤ)}
    {a : Fin N → State Bool} {A : Filters F} {τ β C v ε : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.ClusterProgram
  (Solver Accurate controller pulse objective)

variable [NeZero m] {s : Solver N} {h : ℕ}

/-- The Trotter reference still uses exact exponentials of the original
coefficients. The gates only use the charged polynomial table. -/
theorem one_step (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty) (hf : ∀ i, (F i).card ≤ k)
    (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq (embedded A) (β/n) (tensor a) t))
    (hv : 0 ≤ v) (hq : ∀ t < n*m, (gates p F v t).card ≤ q)
    (hs : Accurate s) (l : ℕ) :
    let K := (FilterTaylor.table A (β/n) (TaylorData.bits q k r (l+5))).value
    let U := controller s p v q k r (l+5) a K
    let φ := trotterSeq (embedded A) (β/n) (tensor a)
    ∀ t < n*m, ‖φ (t+1) - act (U t) (φ t)‖ ≤
      2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * (1 / 2^l)) := by
  intro K U φ t h
  let T := gates p F v t
  let j := index m t
  have ht' := WindowProgram.time_step hn hk hr ht
  have hρ := TaylorData.accuracy hn hk hr ht hF h.le he hf hA ha (hq t h) (l+5)
  have hu : F j ⊆ T := subset_neighborhood p _ hv
  have hK := TaylorData.enlarged (TaylorData.block_error ht' hA q k r (l+5)) hu
  rw [WindowProgram.filter_block _ _ j hu] at hK
  refine certified (trotterSeq_norm_eq_one _ _ (tensor_unit ha) t) (hc t h)
    (embedded_support A j) (embedded_norm hA j) ht' hv hρ hK
    (U := (pulse s T q k r (l+5) a K t).value) ?_
  have hx := hs T (objective T q k r (l+5) a K t).value (l+5)
  simp only [objective,Run.bind,WindowProgram.rightStar_value] at hx
  simp only [pulse,objective,Run.bind,WindowProgram.rightStar_value]
  exact hx

end Qatlib.Papers.QImagTime19.MainResults.TaylorObjective
