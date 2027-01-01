/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowProgram.Compile
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Dyadic input tolerance for all global trajectory prefixes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowResult

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence colors)
open Qatlib.Papers.QImagTime19.MainResults.LayerGrowth (width)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep (factor factor_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel (mass mass_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)

variable {N d m n k r w s b L : ℕ} {C v ε τ : ℝ}
  {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}

variable [NeZero m] {F : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ}

open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit (product product_value product_work)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (domain matrixCost)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)

variable {S T : Finset (Fin N)} {a : Fin N → State Bool} {A : Filters F}
    {q l : ℕ} {β : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.Resource (gateBudget)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount GateCount)
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
open Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport

open Qatlib.Papers.QImagTime19.MainResults.WindowProgram
  (controller physical table_bound work pulseCost gate_size time_step controller_eq data)
open Qatlib.Papers.QImagTime19.MainResults.WindowPulse (bits reach)

/-- Number of input accuracy bits for L chronological updates. -/
def level (L : ℕ) (ε : ℝ) := bits (Real.log (2*L / ε))

omit [NeZero m] in
theorem level_budget (hL : 0 < L) (hε : 0 < ε) :
    (L:ℝ) * (2 * Real.sqrt (Real.exp 1 * (1 / 2 ^ level L ε))) ≤ ε/2 := by
  refine (mul_le_mul_of_nonneg_left (WindowPulse.precision (Real.log (2*L / ε)))
    (Nat.cast_nonneg L)).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

theorem global_budget (hn : 0 < n) (hC : 0 < C) (hε : 0 < ε) (hL : L ≤ n*m) :
    let v := LatticeEvolution.radius C n m (ε/2)
    let l := level (n*m) ε
    (L:ℝ) * (2 * Real.sqrt 2 * Real.exp (-v / (2*C)) +
      2 * Real.sqrt (Real.exp 1 * (1 / 2 ^ l))) ≤ ε := by
  intro v l
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) (by positivity)).trans ?_
  rw [mul_add]
  have ha := LatticeEvolution.budget (m := m) hC hn (half_pos hε)
  have hb := level_budget (Nat.mul_pos hn (Nat.pos_of_neZero m)) hε
  exact (add_le_add ha hb).trans_eq (add_halves ε)

end Qatlib.Papers.QImagTime19.MainResults.WindowResult
