/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalCharge

@[expose] public section

/-!
# Iterative qubitization at a fixed physical model

The user supplies Hermitian system data, arbitrary interaction lists and
diagonal bath populations. The construction supplies a matched generator,
a positive precision threshold and an actual word meeting the requested
error. Query and matrix-gate charges use those same words. Bath synthesis
is charged separately in its dyadic gate set.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}

/-- Eq. (45) on the diagonal-bath ladder model as `ε` decreases. The
constant includes the auxiliary gates and both PREPARE directions.
The query model allows controlled oracles and their adjoints. -/
theorem from_lists (hm : 0 < m) (a : Terms D L) (ha : a.op.IsHermitian)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∃ G : GKSL D, G.ham = a.op ∧ Thermal.Matches G (fun i => (v i).op) p ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let n := count hm G (fun i => (v i).op) ω t ε
        let τ := t / n
        let δ := tolerance m n ε
        0 < n ∧ ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ),
          (∀ i, WellFormedAdjointCircuit (w i)) ∧
          (∀ i, program m a (v i) (ω i) τ (w i) ∈ Matrix.unitaryGroup _ ℂ) ∧
          (charge n (fun i => adjointQueryCount (w i) + adjointGateCount (w i)) : ℝ) ≤
            53000 * printed hm a v ω n t ε ∧
          (∀ i j, j ∈ u i → 1 ≤ j ∧ j ≤ Preparation.precision δ) ∧
          charge n (fun i => (u i).length + 1) ≤ m*n*(Preparation.precision δ + 1) ∧
          inducedOneNorm (fun X => lindbladSemigroup G t X -
            output (J := fun i => Label L (K i))
              (fun i => columns m a (v i) (ω i) τ (w i))
              (fun i => Preparation.prepared (u i)) n X) ≤ ε := by
  obtain ⟨G,hG,h⟩ := Thermal.realize ha (fun i => (v i).op) hp
  have hc := Thermal.cost_nonneg hm G (fun i => (v i).op) ω
  refine ⟨G,hG,h,_,threshold_pos hm ht hc (maximum hm a v ω),?_⟩
  intro ε he hs n τ δ
  obtain ⟨hn,hτ,hL,hκ,hB⟩ := threshold_spec ht hc hm he hs
  obtain ⟨_,w,u,hw,hW,hq,hg,_,hb,hl,he'⟩ := implement hm a hG.symm v p ω h hp ht he
  refine ⟨hn,w,u,hw,hW,?_,hb,hl,he'⟩
  simp only [hq,hg]
  exact sum_charge hm a v ω ht he hn hτ hL hκ hB

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
