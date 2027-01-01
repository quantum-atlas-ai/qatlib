/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowResult.GlobalBits
public import Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost

@[expose] public section

/-!
# Global Trotter-prefix accuracy and circuit counts with locally acquired inputs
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

/-- A single legal program gives the uniform prefix guarantee for any
prescribed term order. Each local polar solve is charged separately. -/
theorem global_circuit (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w)
    (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hC : 0 < C) (hε : 0 < ε)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq (embedded A) (β/n) (tensor a) t)) :
    let v := LatticeEvolution.radius C n m (ε/2)
    let l := level (n*m) ε
    let q := Resource.GlobalCost.sites N k d n m C (ε/2)
    let T := gates p F v
    let K := filterTable A (β/n)
    let U := controller p v q w l a K
    work p v q w l a K (n*m) ≤ n*m * pulseCost q w d l n r ∧
    (∀ t < n*m, Fintype.card (Space (T t)) ≤ 2^q) ∧
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ t < n*m, Implements (U t) (gs t) ∧ Inside (T t) (gs t) ∧
        (gs t).length ≤ gateBudget (T t).card ∧ (T t).card ≤ q) ∧
      ∀ j ≤ n*m, let g := schedule gs j
        reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
        GateCount (reflectionCompile g) ≤ j * gateBudget q ∧ cnots g ≤ j * gateBudget q ∧
        ‖trotterSeq (embedded A) (β/n) (tensor a) j - output g (tensor a)‖ ≤ ε := by
  intro v l q T K U
  have hv : 0 ≤ v := le_max_left _ _
  have hq (t : ℕ) (_ : t < n*m) : (T t).card ≤ q := by
    refine le_min ?_ (gate_size hf p v t)
    simpa using Finset.card_le_univ (T t)
  obtain ⟨hw,hs,gs,hg,hout⟩ := WindowProgram.physical hv he hF hq A (β/n) a w l
  refine ⟨hw,hs,gs,hg,?_⟩
  intro j hj g
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hout j hj
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  rw [h₅,controller_eq hv]
  have hρ := table_bound hn hk hr ht hF he hf hd hA ha hq l
  have hu := LocalSolver.noisy_trajectory (n*m) (embedded_support A) (embedded_norm hA)
    (tensor_unit ha) (time_step hn hk hr ht) hv hc (data p T q w l a K) hρ j hj
  exact hu.trans (global_budget hn hC hε hj)

end Qatlib.Papers.QImagTime19.MainResults.WindowResult
