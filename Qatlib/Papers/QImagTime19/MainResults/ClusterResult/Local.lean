/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterResult.Global

@[expose] public section

/-!
# One cluster-based program for all local observation regions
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
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.WindowPulse (bits reach)

variable {w : ℕ}

/-- The order depends only on geometry and scalar data. The correlation
hypothesis concerns that ordered ideal trajectory. For fixed geometric
data, tolerance, number of sweeps and local solve charge the total cost
is linear in the number of terms. -/
theorem local_circuit (b : ℕ) (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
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
      work s p v q k r l a K (n*m) ≤ n*m * (cost q k l n r + scalarCost (2^q) + h) ∧
      ∃ gs : ℕ → List (ReflectionGate N),
        (∀ t < n*m, Implements (U t) (gs t) ∧ Inside (T t) (gs t) ∧
          (gs t).length ≤ gateBudget (T t).card ∧ (T t).card ≤ q ∧
          Fintype.card (Space (T t)) ≤ 2^q) ∧
        let g := schedule gs (n*m)
        reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
        GateCount (reflectionCompile g) ≤ n*m * gateBudget q ∧ cnots g ≤ n*m * gateBudget q ∧
        ∀ connected, MarginalsWithin connected
          (trotterSeq (embedded A ∘ π) (β/n) (tensor a) (n*m)) (output g (tensor a)) b ε := by
  intro v l q
  obtain ⟨π,level',hl⟩ := LayerColoring.order p v hF hf n
  refine ⟨π,?_⟩
  intro A hA a ha β ht hc T K s hs h hcst U
  let B : Filters (F ∘ π) := fun i => A (π i)
  have hv : 4*C ≤ v := le_max_left _ _
  have hv' := (show 0 ≤ 4*C by positivity).trans hv
  have he' (i : Fin m) : ((F ∘ π) i).Nonempty := he (π i)
  have hf' (i : Fin m) : ((F ∘ π) i).card ≤ k := hf (π i)
  have hd' (i : Fin m) : Diameter p ((F ∘ π) i) w := hd (π i)
  have hA' (i : Fin m) : ‖B i‖ ≤ 1 := hA (π i)
  have hq (t : ℕ) (_ : t < n*m) : (T t).card ≤ q := WindowProgram.gate_size hf' p v t
  have hr' := WindowProgram.permuted hF π
  obtain ⟨hw,gs,hg,hout⟩ := ClusterProgram.compile hv' he' hr' hf' hq a K hcst
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hout (n*m) le_rfl
  refine ⟨hw,gs,hg,h₁,h₂,h₃,h₄,?_⟩
  rw [h₅]
  have hu := one_step hn hk hr ht hr' he' hf' hA' ha hc hv' hq hs (bits (v / (4*C)))
  refine WindowPulse.controlled hC hε (tensor_unit ha) (embedded_support B) he' hd'
    (embedded_norm hA') (WindowProgram.time_step hn hk hr ht) hc
    (show v = reach C n k r d w b ε from rfl) hl ?_
  intro t h
  have hU := supported s p v q k r l a K t
  exact ⟨hU.1,hU.2,(hu t h).trans (WindowPulse.step_budget hC hv)⟩

end Qatlib.Papers.QImagTime19.MainResults.ClusterResult
