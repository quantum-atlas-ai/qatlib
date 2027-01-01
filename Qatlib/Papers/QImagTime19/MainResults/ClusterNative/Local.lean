/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterNative.Replay
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Directly generated native gates for simultaneous local readout accuracy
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

/-- All scalar work for the readouts, the declared solve charge, the
compiler and one execution. For fixed non-size parameters the bound
is linear in the number of terms. The order is fixed before supplying
the coefficient matrices and the named host wire is already in use. -/
theorem local_circuit (i : Fin N) (b : ℕ) (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (hC : 0 < C) (hε : 0 < ε)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w) :
    let v := reach C n k r d w b ε
    let l := bits (v / (4*C)) + 1
    let q := k * (2*⌊v⌋₊+1)^d
    ∃ π : Equiv.Perm (Fin m), ∀ A : Filters F, (∀ i, ‖A i‖ ≤ 1) →
      ∀ a : Fin N → State Bool, (∀ i, ‖a i‖ = 1) →
      ∀ β : ℝ, 192*k*r*|β| ≤ 1 →
      (∀ t < n*m, Clustering p C (trotterSeq (embedded A ∘ π) (β/n) (tensor a) t)) →
      let T := gates p (F ∘ π) v
      let K := filterTable (S := F ∘ π) (fun i => A (π i)) (β/n)
      ∀ s : Solver N, Accurate s → ∀ h : ℕ, Charge s q l h →
      let U := controller s p v q k r l a K
      let es := nativeSteps i T U
      let g := schedule es (n*m)
      (∀ t < n*m, Implements (U t) (es t) ∧ Inside (T t) (es t)) ∧
      reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
      GateCount (reflectionCompile g) ≤ n*m*gateBound q ∧ cnots g ≤ n*m*gateBound q ∧
      total i s p v q k r l a K (n*m) (n*m) ≤ n*m*price q k l n r h ∧
      ∀ connected, MarginalsWithin connected
        (trotterSeq (embedded A ∘ π) (β/n) (tensor a) (n*m)) (output g (tensor a)) b ε := by
  intro v l q
  obtain ⟨π,hπ⟩ := ClusterResult.local_circuit b hn hk hr hC hε hF he hf hd
  refine ⟨π,?_⟩
  intro A hA a ha β ht hc T K s hs h hcst U es g
  obtain ⟨hw,gs,hg,_,_,_,_,herr⟩ := hπ A hA a ha β ht hc s hs h hcst
  have hv : 0 ≤ v := (show 0 ≤ 4*C by positivity).trans (le_max_left _ _)
  have he' (j : Fin m) : ((F ∘ π) j).Nonempty := he (π j)
  obtain ⟨hm,hp⟩ := replay i hv he' (gs:=gs) hw
    (fun t h => ⟨(hg t h).1,(hg t h).2.2.2.1⟩)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,ho⟩ := hp (n*m) le_rfl
  refine ⟨hm,h₁,h₂,h₃,h₄,h₅,?_⟩
  rw [show output g (tensor a) = _ from ho _]
  exact herr

end Qatlib.Papers.QImagTime19.MainResults.ClusterNative
