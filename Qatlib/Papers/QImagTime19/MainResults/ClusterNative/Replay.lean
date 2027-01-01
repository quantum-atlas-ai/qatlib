/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterNative.Budget

@[expose] public section

/-!
# Count and execute the generated list on the specified physical sites
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterNative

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

/-- Charge all computed pulses plus the actual arithmetic of the
compiler and the executed gates through prefix j. -/
def total (i : Fin N) (s : Solver N) (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ)
    (q k r l : ℕ) (a : Fin N → State Bool) (K : Filters F) (L j : ℕ) :=
  let T := gates p F v
  let U := controller s p v q k r l a K
  work s p v q k r l a K L + (nativeTotalWork i T U j +
    GateCount (reflectionCompile (schedule (nativeSteps i T U) j)))

/-- Replace any correct physical realization by the computed Givens
list and retain its exact action even on inputs outside the experiment. -/
theorem replay (i : Fin N) (hv : 0 ≤ v) (he : ∀ j, (F j).Nonempty)
    {K : Filters F} {gs : ℕ → List (ReflectionGate N)}
    (hw : work s p v q k r l a K (n*m) ≤ n*m*(cost q k l n r + scalarCost (2^q) + h))
    (hg : ∀ t < n*m,
      Implements (controller s p v q k r l a K t) (gs t) ∧ (gates p F v t).card ≤ q) :
    let T := gates p F v
    let U := controller s p v q k r l a K
    let es := nativeSteps i T U
    (∀ t < n*m, Implements (U t) (es t) ∧ Inside (T t) (es t)) ∧
    ∀ j ≤ n*m, let g := schedule es j
      reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
      GateCount (reflectionCompile g) ≤ j*gateBound q ∧ cnots g ≤ j*gateBound q ∧
      total i s p v q k r l a K (n*m) j ≤ n*m*price q k l n r h ∧
      ∀ ψ, output g ψ = output (schedule gs j) ψ := by
  intro T U es
  have hl (t : ℕ) (_ : t < n*m) : LocalUnitary (splitSites (T t)) (U t) :=
    (supported s p v q k r l a K t).1
  obtain ⟨ha,hb⟩ := compile_native_sequence i hl (fun t h => (hg t h).2)
  refine ⟨?_,?_⟩
  · intro t ht
    have hn : (T t).Nonempty := (he _).mono (subset_neighborhood p _ hv)
    have hh := (ha t ht).2.1
    rw [physical,ite_eq_left hn] at hh
    exact ⟨(ha t ht).1,hh⟩
  intro j hj g
  obtain ⟨h₁,h₂,_,_,h₃,h₄,_,hw',ho⟩ := hb j hj
  refine ⟨h₁,h₂,h₃,h₄,?_,?_⟩
  · rw [price,mul_add]
    exact Nat.add_le_add hw (hw'.trans (Nat.mul_le_mul_right _ hj))
  intro ψ
  exact (ho ψ).trans (output_eq (U := U) (fun t ht => (hg t (ht.trans_le hj)).1) ψ).symm

end Qatlib.Papers.QImagTime19.MainResults.ClusterNative
