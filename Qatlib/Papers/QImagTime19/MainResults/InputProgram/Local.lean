/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.InputProgram.Execution
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite linear-cost program for simultaneous local targets at fixed local parameters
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

/-- A single computed word for all small regions. The order is chosen
using only geometry and the scalar parameters, before any coefficients
are read. The ideal correlation assumption applies to that same order.
Real arithmetic and native gates are charged from the original blocks. -/
theorem local_circuit (i : Fin N) (b : ℕ) (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (hC : 0 < C) (hε : 0 < ε)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w) :
    let v := WindowPulse.reach C n k r d w b ε
    let l := WindowPulse.bits (v / (4*C)) + 5
    let q := k * (2*⌊v⌋₊+1)^d
    ∃ π : Equiv.Perm (Fin m), ∀ A : Filters F, (∀ i, ‖A i‖ ≤ 1) →
      ∀ a : Fin N → State Bool, (∀ i, ‖a i‖ = 1) →
      ∀ β : ℝ, 192*k*r*|β| ≤ 1 →
      (∀ t < n*m, Clustering p C (trotterSeq (embedded A ∘ π) (β/n) (tensor a) t)) →
      let z := build i p v q k r l a (F := F ∘ π) (fun j => A (π j)) (β/n) (n*m)
      reflectionLegal z.value ∧ QueryCount (reflectionCompile z.value) = 0 ∧
      GateCount (reflectionCompile z.value) ≤ n*m*gateBound q ∧ cnots z.value ≤ n*m*gateBound q ∧
      z.work + GateCount (reflectionCompile z.value) ≤ N * InputCost.count q k l n r r ∧
      ∀ connected, MarginalsWithin connected
        (trotterSeq (embedded A ∘ π) (β/n) (tensor a) (n*m)) (output z.value (tensor a)) b ε := by
  intro v l q
  obtain ⟨π,level',hl⟩ := LayerColoring.order p v hF hf n
  refine ⟨π,?_⟩
  intro A hA a ha β ht hc z
  let T := gates p (F ∘ π) v
  let B : Filters (F ∘ π) := fun j => A (π j)
  let K := (FilterTaylor.table B (β/n) (TaylorData.bits q k r l)).value
  have hv : 4*C ≤ v := le_max_left _ _
  have hv' := (show 0 ≤ 4*C by positivity).trans hv
  have he' (j : Fin m) : ((F ∘ π) j).Nonempty := he (π j)
  have hf' (j : Fin m) : ((F ∘ π) j).card ≤ k := hf (π j)
  have hd' (j : Fin m) : Diameter p ((F ∘ π) j) w := hd (π j)
  have hA' (j : Fin m) : ‖B j‖ ≤ 1 := hA (π j)
  have hq (t : ℕ) (_ : t < n*m) : (T t).card ≤ q := WindowProgram.gate_size hf' p v t
  have hr' := WindowProgram.permuted hF π
  obtain ⟨h₁,h₂,h₃,h₄,h₅,ho⟩ := (execution i hr' he' hf' hv' hq a B (β/n) l).2 (n*m) le_rfl
  refine ⟨h₁,h₂,h₃,h₄,h₅.trans (InputCost.linear he hF q k l n),?_⟩
  rw [show output z.value (tensor a) = _ from ho _]
  have hu := TaylorObjective.one_step hn hk hr ht hr' he' hf' hA' ha hc hv' hq
    JacobiSolver.accurate (WindowPulse.bits (v / (4*C)))
  refine WindowPulse.controlled hC hε (tensor_unit ha) (CutContraction.embedded_support B) he' hd'
    (CutContraction.embedded_norm hA') (WindowProgram.time_step hn hk hr ht) hc
    (show v = WindowPulse.reach C n k r d w b ε from rfl) hl ?_
  intro t h
  have hU := supported localSolve p v q k r l a K t
  exact ⟨hU.1,hU.2,(hu t h).trans (WindowPulse.step_budget hC hv)⟩

end Qatlib.Papers.QImagTime19.MainResults.InputProgram
