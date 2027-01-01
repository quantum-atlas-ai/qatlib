/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectExpansion
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalLayouts

@[expose] public section

/-!
# One unamplified implementation with both discard schedules

Each pulse may use its own accuracy certificate, so the implementation
can also be used with a pass count selected independently of the work bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}

/-- The exact words, precision and preparation costs for a repeated run.
The layouts are compared on arbitrary system matrices. -/
def Runs (G : GKSL D) (a : Terms D L) (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (n : ℕ) (t ε : ℝ) (d : Fin m → ℕ) (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ) : Prop :=
  let τ := t/n
  let δ := tolerance m n ε
  let c := fun i => weight m a (v i) (ω i) τ
  (∀ i, Produced (start L (K i)) (c i) τ (d i) (w i)) ∧
    (∀ i, WellFormedAdjointCircuit (w i)) ∧
    (∀ i, program m a (v i) (ω i) τ (w i) ∈ Matrix.unitaryGroup _ ℂ) ∧
    (∀ i, adjointQueryCount (w i) = selects (coefficientMass (c i)) (d i)) ∧
    (∀ i, adjointGateCount (w i) = fixed (coefficientMass (c i)) (d i)) ∧
    (∀ i, 2 * |p i - Preparation.probability (u i)| ≤ δ) ∧
    (∀ i j, j ∈ u i → 1 ≤ j ∧ j ≤ Preparation.precision δ) ∧
    charge n (fun i => (u i).length + 1) ≤ m*n*(Preparation.precision δ + 1) ∧
    Layouts G a v ω n t ε w u

/-- Compile any accurate ideal bath schedule with a sufficient local polynomial
order for each collision. Half the total error is reserved for the schedule. -/
theorem run {G : GKSL D} (hm : 0 < m) (a : Terms D L) (ha : a.op = G.ham)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) {n : ℕ} (hn : 0 < n)
    (hc : correspondenceError G (Thermal.baths G.ham (fun i => (v i).op) ω t n)
      (fun i => Thermal.state (p i)) t n ≤ ε/2)
    (d : Fin m → ℕ) (hs : ∀ i, Sufficient
      (coefficientMass (weight m a (v i) (ω i) (t/n)) * (t/n)) (tolerance m n ε / 2) (d i)) :
    ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ), Runs G a v p ω n t ε d w u := by
  let τ := t/n
  let δ := tolerance m n ε
  have hd : 0 < δ := tolerance_pos hm hn he
  have hH : a.op.IsHermitian := ha.symm ▸ G.hamHermitian
  choose w hw hx hq hg hW hew using fun i =>
    pulse (start L (K i)) (weight m a (v i) (ω i) τ) (branch a (v i))
      (branch_unitary a (v i)) _
      (Thermal.joint_hermitian (Thermal.share_hermitian hH m) _ _ _)
      (hamiltonian m a (v i) (ω i) τ) τ (half_pos hd) (hs i)
  choose u hl hb hp' _ using fun i => Preparation.synthesize (hp i).1 (hp i).2 hd
  refine ⟨w,u,hw,hx,hW,hq,hg,hp',hb,charge_le _ _ hl,layouts_of_output G a v ω n t ε w u hW ?_⟩
  simp only [Preparation.prepared_eq]
  let M := Thermal.baths G.ham (fun i => (v i).op) ω t n
  have hU (i : Fin m) :
      ‖columns m a (v i) (ω i) τ (w i) -
        initial (I := Fin D × Fin 2) (start L (K i)) * Execution.pulse (M i) τ‖ ≤ δ/2 := by
    have hh := hew i
    rw [ha,HamiltonianEvolution,neg_mul] at hh
    exact hh
  have ht' := accumulate (J := fun i => Label L (K i)) G
    (baths_hermitian G (fun i => (v i).op) ω t n)
    (fun i => IsIsometry.mul (unitary_iso (hW i)) (initial_isometry (start L (K i))))
    _ hp (fun i => Preparation.probability_range (u i)) ht.le n
    (δ := 2 * δ) (η := δ/2) (fun i => by linarith [hp' i]) hU
  refine ht'.trans ((add_le_add_left hc _).trans ?_)
  unfold δ tolerance
  exact le_of_eq (by field_simp; ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
