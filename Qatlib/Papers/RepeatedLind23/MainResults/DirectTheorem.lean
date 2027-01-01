/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectPasses

@[expose] public section

/-!
# Uniform work bound for the unamplified repeated-interaction simulator

The input is a Hermitian system list, arbitrary coupling lists, signed
frequencies and diagonal bath populations. The conclusion supplies all
words, bath preparations, both discard schedules and the work estimate
with a common numerical constant.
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
open Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization

variable {n : ℕ} {t ε : ℝ}

/-- The same bound holds at every integer above the explicit threshold.
Controlled SELECT, its adjoint and all fixed matrix gates are charged. -/
theorem above_threshold {G : GKSL D} (hm : 0 < m) (a : Terms D L) (ha : a.op = G.ham)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (h : Thermal.Matches G (fun i => (v i).op) p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ht : 0 < t) (he : 0 < ε) (hL : 1 < Real.log (1/ε))
    (hs : passCount m t (Thermal.cost hm G (fun i => (v i).op) ω) ε ≤ n) :
    0 < n ∧ ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ),
      Runs G a v p ω n t ε (degrees a v ω n t ε) w u ∧
        (work n w : ℝ) ≤ 533 * printed hm a v ω n t ε := by
  have he' := accuracy_range he hL
  obtain ⟨hl,hf⟩ := pass_spec hs
  obtain ⟨hn,w,u,hw⟩ := schedule hm a ha v p ω h hp ht he he' hl
  exact ⟨hn,w,u,hw,printed_cost hm hn ht he he' hL hf hw⟩

/-- An explicit realization of the bound in (45) and (51) on the physical
ladder model. All model parameters may vary. The log domain is independent
of the model. The pass count is sufficient and includes integer rounding. -/
theorem of_lists (hm : 0 < m) (a : Terms D L) (ha : a.op.IsHermitian)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ G : GKSL D, G.ham = a.op ∧ Thermal.Matches G (fun i => (v i).op) p ∧
      ∀ t ε : ℝ, 0 < t → 0 < ε → 1 < Real.log (1/ε) →
        let C := Thermal.cost hm G (fun i => (v i).op) ω
        let n := passCount m t C ε
        0 < n ∧ (n : ℝ) < requested m t C ε + 1 ∧
          (n : ℝ) < (t + 2*t^2*C + m + 2) / ε ∧
          ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ),
            Runs G a v p ω n t ε (degrees a v ω n t ε) w u ∧
              (work n w : ℝ) ≤ 533 * printed hm a v ω n t ε := by
  obtain ⟨G,hG,h⟩ := Thermal.realize ha (fun i => (v i).op) hp
  refine ⟨G,hG,h,?_⟩
  intro t ε ht he hL C n
  have hc : 0 ≤ C := Thermal.cost_nonneg hm G (fun i => (v i).op) ω
  obtain ⟨h₁,h₂⟩ := pass_bound m ht hc he (accuracy_range he hL)
  obtain ⟨hn,hw⟩ := above_threshold hm a hG.symm v p ω h hp ht he hL (le_refl n)
  exact ⟨hn,h₁,h₂,hw⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
