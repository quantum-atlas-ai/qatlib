/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiSolver.Physical
public import Qatlib.Papers.QImagTime19.MainResults.ClusterNative.Global

@[expose] public section

/-!
# Global QITE from local exponential blocks by a finite numerical solver
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiResult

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
  (Solver Accurate Charge svd svd_charge svd_accurate work controller supported one_step)
open Qatlib.Papers.QImagTime19.MainResults.WindowResult (level global_budget)
open Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost (curve sites)
open Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth (slope exponent budget)

variable [NeZero m] {s : Solver N} {h : ℕ}

open Qatlib.Papers.QImagTime19.MainResults.Resource (gateBudget)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount GateCount)
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
open Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.WindowPulse (bits reach)

variable {w : ℕ}
open Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
  (nativeSteps nativeTotalWork gateBound compile_native_sequence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence (output_eq)
open Qatlib.Papers.QImagTime19.MainResults.ClusterNative (total price)
open Qatlib.Papers.QImagTime19.MainResults.JacobiSolver (localSolve charge)

/-- All real arithmetic for signed readouts, finite unitary optimization,
gate parameters and one native execution is charged. Only the original
m local matrix exponentials are supplied. The precision certificate does
not assume positive reconstructed tables or nonzero singular values. -/
theorem global_circuit (i : Fin N) (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty) (hf : ∀ i, (F i).card ≤ k)
    (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq (embedded A) (β/n) (tensor a) t))
    (hC : 0 < C) (hε : 0 < ε) (hd : 1 ≤ d) :
    let v := LatticeEvolution.radius C n m (ε/2)
    let l := level (n*m) ε + 1
    let q := sites N k d n m C (ε/2)
    let T := gates p F v
    let K := filterTable A (β/n)
    let U := controller localSolve p v q k r l a K
    let es := nativeSteps i T U
    (∀ t < n*m, Implements (U t) (es t) ∧ Inside (T t) (es t)) ∧
    (∀ j ≤ n*m, let g := schedule es j
      reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
      GateCount (reflectionCompile g) ≤ j*gateBound q ∧ cnots g ≤ j*gateBound q ∧
      total i localSolve p v q k r l a K (n*m) j ≤ n*m*price q k l n r (charge q l) ∧
      (total i localSolve p v q k r l a K (n*m) j : ℝ) ≤
        (↑(1429+8*r:ℕ):ℝ) * curve (exponent C ε k d (slope k r)) d (n*m) ∧
      ‖trotterSeq (embedded A) (β/n) (tensor a) j - output g (tensor a)‖ ≤ ε) ∧
    (0 ≤ β → LocalSolver.NormalizedProduct.productCycles (embedded A) β ε ≤ n →
      ‖imaginaryStep (∑ j, embedded A j) β (tensor a) -
        output (schedule es (n*m)) (tensor a)‖ ≤ 2*ε) := by
  intro v l q T K
  have hh := ClusterNative.global_circuit i hn hk hr ht hF he hf hA ha hc hC hε hd
    JacobiSolver.accurate 1305 5 (JacobiSolver.charged q l) (JacobiSolver.exponential q l)
  have hs : 5 ≤ slope k r := by unfold ClusterGrowth.slope; omega
  rw [max_eq_left hs] at hh
  exact hh

end Qatlib.Papers.QImagTime19.MainResults.JacobiResult
