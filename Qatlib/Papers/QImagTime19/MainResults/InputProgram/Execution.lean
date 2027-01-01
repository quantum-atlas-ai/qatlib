/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.InputProgram.Build

@[expose] public section

/-!
# Accuracy-independent semantics of the generated numerical program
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

/-- Compilation and execution use the same list on the stated sites.
No outside address is used for a phase on a nonempty pulse domain. -/
theorem execution (i : Fin N) (hF : Incidence F r) (he : ∀ t, (F t).Nonempty)
    (hf : ∀ t, (F t).card ≤ k) (hv : 0 ≤ v)
    (hq : ∀ t < n*m, (gates p F v t).card ≤ q)
    (a : Fin N → State Bool) (A : Filters F) (τ : ℝ) (l : ℕ) :
    let K := (FilterTaylor.table A τ (TaylorData.bits q k r l)).value
    let T := gates p F v
    let U := controller localSolve p v q k r l a K
    (∀ t < n*m, Implements (U t) (emit i (T t) q k r l a K t).value ∧
      Inside (T t) (emit i (T t) q k r l a K t).value) ∧
    ∀ j ≤ n*m, let z := build i p v q k r l a A τ j
      reflectionLegal z.value ∧ QueryCount (reflectionCompile z.value) = 0 ∧
      GateCount (reflectionCompile z.value) ≤ j*gateBound q ∧ cnots z.value ≤ j*gateBound q ∧
      z.work + GateCount (reflectionCompile z.value) ≤ InputCost.count q k l n m r ∧
      ∀ ψ, output z.value ψ = qiteSeq U ψ j := by
  intro K T U
  have hl (t : ℕ) (_ : t < n*m) : LocalUnitary (splitSites (T t)) (U t) :=
    (supported localSolve p v q k r l a K t).1
  obtain ⟨hg,hout⟩ := compile_native_sequence i hl hq
  obtain ⟨hw,_⟩ := ClusterProgram.compile hv he hF hf hq a K (JacobiSolver.charged q l)
  refine ⟨?_,?_⟩
  · intro t ht
    have hn : (T t).Nonempty := (he _).mono (subset_neighborhood p _ hv)
    have hh := (hg t ht).2.1
    rw [Resource.EmptySupport.physical,ite_eq_left hn] at hh
    rw [emit_eq]
    exact ⟨(hg t ht).1,hh⟩
  intro j hj z
  obtain ⟨h₁,h₂,_,_,h₃,h₄,_,h₅,ho⟩ := hout j hj
  unfold z
  rw [build_value,build_work]
  refine ⟨h₁,h₂,h₃,h₄,?_,ho⟩
  have hm : ClusterProgram.work localSolve p v q k r l a K j ≤
      ClusterProgram.work localSolve p v q k r l a K (n*m) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hj)
  rw [InputCost.count,ClusterNative.price,mul_add,add_assoc,add_assoc]
  exact Nat.add_le_add (FilterTaylor.table_work hf A τ _)
    (Nat.add_le_add (hm.trans hw) (h₅.trans (Nat.mul_le_mul_right _ hj)))

end Qatlib.Papers.QImagTime19.MainResults.InputProgram
