/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowProgram.Uniform
public import Qatlib.Papers.QImagTime19.MainResults.Resource.LocalCircuit

@[expose] public section

/-!
# Execution and input charges on the same sequence of physical domains
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowProgram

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

/-- After acquisition and the local singular vector calls, a legal one-qubit
and CNOT sequence realizes every prefix. Synthesis is existential. -/
theorem physical (hv : 0 ≤ v)
    (he : ∀ i, (F i).Nonempty) (hF : Incidence F r)
    (hq : ∀ t < n*m, (gates p F v t).card ≤ q)
    (A : Filters F) (τ : ℝ) (a : Fin N → State Bool) (w l : ℕ) :
    let T := gates p F v
    let K := filterTable A τ
    let U := controller p v q w l a K
    work p v q w l a K (n*m) ≤ n*m * pulseCost q w d l n r ∧
    (∀ t < n*m, Fintype.card (Space (T t)) ≤ 2^q) ∧
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ t < n*m, Implements (U t) (gs t) ∧ Inside (T t) (gs t) ∧
        (gs t).length ≤ gateBudget (T t).card ∧ (T t).card ≤ q) ∧
      ∀ j ≤ n*m, let g := schedule gs j
        reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
        GateCount (reflectionCompile g) ≤ j * gateBudget q ∧ cnots g ≤ j * gateBudget q ∧
        ∀ y, output g y = qiteSeq U y j := by
  intro T K U
  obtain ⟨h₁,h₂⟩ := work_le he hF K a hq w l
  obtain ⟨i,_⟩ := he (index m 0)
  obtain ⟨gs,hg,hg'⟩ := compile_sequence (U := U) (S := T) i
    (fun t _ => local_pulse hv A τ a p q w l t) hq
  refine ⟨h₁,h₂,gs,?_,?_⟩
  · intro t h
    have hn : (T t).Nonempty := (he _).mono (subset_neighborhood p _ hv)
    obtain ⟨hi,hw,hb,_⟩ := hg t h
    rw [Resource.EmptySupport.physical,ite_eq_left hn] at hw
    exact ⟨hi,hw,hb,hq t h⟩
  · intro j hj g
    obtain ⟨hl,ho,_,hb,htwo,hout⟩ := hg' j hj
    exact ⟨hl,ho,hb,htwo,hout⟩

end Qatlib.Papers.QImagTime19.MainResults.WindowProgram
