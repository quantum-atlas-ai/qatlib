/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterProgram.Compile
public import Qatlib.Papers.QImagTime19.MainResults.ClusterProgram.Trajectory

@[expose] public section

/-!
# Uniform prefix accuracy of the cluster-based physical program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterResult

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

/-- A legal gate program at the original Trotter order. Input and
solver accuracies both refer to the same dyadic precision index. -/
theorem global_circuit (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty) (hf : ∀ i, (F i).card ≤ k)
    (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq (embedded A) (β/n) (tensor a) t))
    (hC : 0 < C) (hε : 0 < ε) (hs : Accurate s) :
    let v := LatticeEvolution.radius C n m (ε/2)
    let l := level (n*m) ε + 1
    let q := sites N k d n m C (ε/2)
    let T := gates p F v
    let K := filterTable A (β/n)
    let U := controller s p v q k r l a K
    Charge s q l h →
    work s p v q k r l a K (n*m) ≤ n*m * (cost q k l n r + scalarCost (2^q) + h) ∧
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ t < n*m, Implements (U t) (gs t) ∧ Inside (T t) (gs t) ∧
        (gs t).length ≤ gateBudget (T t).card ∧ (T t).card ≤ q ∧
        Fintype.card (Space (T t)) ≤ 2^q) ∧
      ∀ j ≤ n*m, let g := schedule gs j
        reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
        GateCount (reflectionCompile g) ≤ j * gateBudget q ∧ cnots g ≤ j * gateBudget q ∧
        ‖trotterSeq (embedded A) (β/n) (tensor a) j - output g (tensor a)‖ ≤ ε := by
  intro v l q T K U hcost
  have hv : 0 ≤ v := le_max_left _ _
  have hq (t : ℕ) (_ : t < n*m) : (T t).card ≤ q := by
    refine le_min ?_ (WindowProgram.gate_size hf p v t)
    simpa using Finset.card_le_univ (T t)
  obtain ⟨hw,gs,hg,hout⟩ := ClusterProgram.compile hv he hF hf hq a K hcost
  refine ⟨hw,gs,hg,?_⟩
  intro j hj g
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hout j hj
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  rw [h₅]
  have hu := one_step hn hk hr ht hF he hf hA ha hc hv hq hs (level (n*m) ε)
  refine accumulated_error_le j _ _ (Ψ := qiteSeq U (tensor a))
    (Φ := trotterSeq (embedded A) (β/n) (tensor a)) rfl ?_ (global_budget hn hC hε hj)
  intro i hi
  rw [qiteSeq]
  exact LatticeEvolution.propagate (supported s p v q k r l a K i).2 _ (hu i (hi.trans_le hj))

end Qatlib.Papers.QImagTime19.MainResults.ClusterResult
