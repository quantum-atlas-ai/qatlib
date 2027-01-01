/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.InputProgram.Execution

@[expose] public section

/-!
# Global QITE from original coefficients with finite scalar arithmetic and native gates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.InputProgram

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (Filters filterTable embedded tensor_unit)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone (gates)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.ClusterProgram (controller supported)
open Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth (exponent slope)
open Qatlib.Papers.QImagTime19.MainResults.WindowResult (level)
open Qatlib.Papers.QImagTime19.MainResults.JacobiSolver (localSolve charge)
open Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost (sites curve)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
open Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
  (nativeSteps nativeTotalWork gateBound compile_native_sequence)
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount GateCount)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

variable {N d m n k q r l w : ℕ} [NeZero m] {F : Fin m → Finset (Fin N)}
  {p : Fin N ↪ (Fin d → ℤ)} {A K : Filters F} {a : Fin N → State Bool}
  {τ β C v ε : ℝ}

/-- All prefix estimates hold at the original term order. Count the real
arithmetic starting with matrix blocks, including the finite Taylor step,
signed readouts, numerical optimization, Givens compiler, and execution.
Indexing, wire layout and bit precision are separate. The continuous-time
guarantee explicitly requires a sufficient product-formula count. -/
theorem global_circuit (i : Fin N) (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty) (hf : ∀ i, (F i).card ≤ k)
    (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq (embedded A) (β/n) (tensor a) t))
    (hC : 0 < C) (hε : 0 < ε) (hd : 1 ≤ d) :
    let v := LatticeEvolution.radius C n m (ε/2)
    let l := level (n*m) ε + 5
    let q := sites N k d n m C (ε/2)
    let program := build i p v q k r l a A (β/n)
    (∀ j ≤ n*m, let z := program j
      reflectionLegal z.value ∧ QueryCount (reflectionCompile z.value) = 0 ∧
      GateCount (reflectionCompile z.value) ≤ j*gateBound q ∧ cnots z.value ≤ j*gateBound q ∧
      z.work + GateCount (reflectionCompile z.value) ≤ InputCost.count q k l n m r ∧
      (↑(z.work + GateCount (reflectionCompile z.value) : ℕ) : ℝ) ≤
        InputCost.multiplier k r * curve (exponent C ε k d (slope k r)) d (n*m) ∧
      ‖trotterSeq (embedded A) (β/n) (tensor a) j - output z.value (tensor a)‖ ≤ ε) ∧
    (0 ≤ β → LocalSolver.NormalizedProduct.productCycles (embedded A) β ε ≤ n →
      ‖imaginaryStep (∑ j, embedded A j) β (tensor a) -
        output (program (n*m)).value (tensor a)‖ ≤ 2*ε) := by
  intro v l q program
  have hv : 0 ≤ v := le_max_left _ _
  have hq (t : ℕ) (_ : t < n*m) : (gates p F v t).card ≤ q := by
    refine le_min ?_ (WindowProgram.gate_size hf p v t)
    simpa using Finset.card_le_univ (gates p F v t)
  let K := (FilterTaylor.table A (β/n) (TaylorData.bits q k r l)).value
  let U := controller localSolve p v q k r l a K
  have ho := (execution i hF he hf hv hq a A (β/n) l).2
  have hu := TaylorObjective.one_step hn hk hr ht hF he hf hA ha hc hv hq
    JacobiSolver.accurate (level (n*m) ε)
  have herr (j : ℕ) (hj : j ≤ n*m) :
      ‖trotterSeq (embedded A) (β/n) (tensor a) j - output (program j).value (tensor a)‖ ≤ ε := by
    rw [show output (program j).value (tensor a) = _ from (ho j hj).2.2.2.2.2 _]
    refine accumulated_error_le j _ _ (Ψ := qiteSeq U (tensor a))
      (Φ := trotterSeq (embedded A) (β/n) (tensor a)) rfl ?_ (WindowResult.global_budget hn hC hε hj)
    intro t h
    rw [qiteSeq]
    exact LatticeEvolution.propagate (supported localSolve p v q k r l a K t).2 _ (hu t (h.trans_le hj))
  constructor
  · intro j hj z
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := ho j hj
    exact ⟨h₁,h₂,h₃,h₄,h₅,(Nat.cast_le.mpr h₅).trans
      (InputCost.quasi hC hε hd hn (Nat.pos_of_neZero m) N k r),herr j hj⟩
  intro hβ hcycles
  have hx := (LocalSolver.NormalizedProduct.product_budget
    (embedded A) (tensor_unit ha) hβ hε hcycles).2.2
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (trotterSeq (embedded A) (β/n) (tensor a) (n*m)) _).trans
    (add_le_add hx (herr (n*m) le_rfl))

end Qatlib.Papers.QImagTime19.MainResults.InputProgram
