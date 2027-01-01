/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterProgram.Pulse

@[expose] public section

/-!
# Arithmetic, solver dimension and implementation of every program prefix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterProgram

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

variable [NeZero m] {s : Solver N} {h : ℕ}

open Qatlib.Papers.QImagTime19.MainResults.Resource (gateBudget)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount GateCount)
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
open Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport

/-- Evaluate each pulse once, including the declared charge of the solver. -/
def work (s : Solver N) (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (q k r l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) (L : ℕ) :=
  ∑ t ∈ range L, (pulse s (gates p F v t) q k r l a K t).work

theorem compile (hv : 0 ≤ v) (he : ∀ i, (F i).Nonempty) (hF : Incidence F r)
    (hf : ∀ i, (F i).card ≤ k) (hq : ∀ t < n*m, (gates p F v t).card ≤ q)
    (a : Fin N → State Bool) (K : Filters F) (hs : Charge s q l h) :
    let T := gates p F v
    let U := controller s p v q k r l a K
    work s p v q k r l a K (n*m) ≤ n*m * (cost q k l n r + scalarCost (2^q) + h) ∧
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ t < n*m, Implements (U t) (gs t) ∧ Inside (T t) (gs t) ∧
        (gs t).length ≤ gateBudget (T t).card ∧ (T t).card ≤ q ∧
        Fintype.card (Space (T t)) ≤ 2^q) ∧
      ∀ j ≤ n*m, let g := schedule gs j
        reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
        GateCount (reflectionCompile g) ≤ j * gateBudget q ∧ cnots g ≤ j * gateBudget q ∧
        ∀ y, output g y = qiteSeq U y j := by
  intro T U
  obtain ⟨i,_⟩ := he (index m 0)
  obtain ⟨gs,hg,hg'⟩ := compile_sequence (U := U) (S := T) i
    (fun t _ => (supported s p v q k r l a K t).1) hq
  refine ⟨?_,gs,?_,?_⟩
  · calc
      _ ≤ ∑ _t ∈ range (n*m), (cost q k l n r + scalarCost (2^q) + h) := by
        refine sum_le_sum fun t ht => ?_
        exact pulse_work he hF hf (mem_range.mp ht).le (hq t (mem_range.mp ht)) a K hs
      _ = _ := by simp
  · intro t ht
    have hn : (T t).Nonempty := (he _).mono (subset_neighborhood p _ hv)
    obtain ⟨hi,hw,hb,_⟩ := hg t ht
    rw [physical,ite_eq_left hn] at hw
    refine ⟨hi,hw,hb,hq t ht,?_⟩
    rw [WindowWork.count]
    exact Nat.pow_le_pow_right (by decide) (hq t ht)
  · intro j hj g
    obtain ⟨hl,ho,_,hb,htwo,hout⟩ := hg' j hj
    exact ⟨hl,ho,hb,htwo,hout⟩

end Qatlib.Papers.QImagTime19.MainResults.ClusterProgram
