/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryFamilies

@[expose] public section

/-!
# Approximating a finite RI map as the target of simulation

The target is the actual ordered product of exact collision channels,
as discussed at the start of Section VI. No limiting generator or
small-step hypothesis is needed in the error comparison.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.FiniteRI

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

open Qatlib.Papers.RepeatedLind23.MainResults.Deferred
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

variable {D m : ℕ} {J : Fin m → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
/-- The direct implementation error against the exact repeated map. -/
theorem implementation {M : Fin m → Joint D} (hh : ∀ i, (M i).IsHermitian)
    {K : ∀ i, Columns (J i) D} (hk : ∀ i, IsIsometry (K i)) (z : ∀ i, J i)
    {p q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {t : ℝ} (n : ℕ) {δ η : ℝ}
    (hδ : ∀ i, 2 * |p i-q i| + 2 * η ≤ δ)
    (he : ∀ i, ‖K i - initial (I := Fin D × Fin 2) (z i) * pulse (M i) (t/n)‖ ≤ η) :
    inducedOneNorm (fun X => riComposite M (fun i => Thermal.state (p i)) t n X -
      Signal.output K (fun i => Thermal.state (q i)) n X) ≤
      (m*n : ℕ) * δ := by
  let U := fun i => pulse (M i) (t/n)
  let B := fun i => Thermal.state (p i)
  let f := fun i => riStepMap (U i) (B i)
  let g := fun i => channel (K i) (Thermal.state (q i))
  have h (i : Fin m) (Y Z : Operator D) (hy : Y.traceNorm ≤ 1) :
      (f i Y).traceNorm ≤ 1 ∧ (f i Y - g i Z).traceNorm ≤ δ + (Y-Z).traceNorm := by
    have hu : U i ∈ Matrix.unitaryGroup _ ℂ := pulse_unitary (hh i) _
    refine ⟨(Collision.map_le ⟨_,hu⟩ (Thermal.state_density (hp i).1 (hp i).2) Y).trans hy,?_⟩
    rw [← sub_add_sub_cancel _ (g i Y) _]
    refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hη := (norm_nonneg _).trans (he i)
      exact (channel_error (p := p i) (hk i) hu (z i) (hq i) (he i) Y).trans
        ((mul_le_of_le_one_right (by positivity) hy).trans (hδ i))
    · unfold g
      rw [channel_difference]
      exact channel_contraction (hk i) (Thermal.state_density (hq i).1 (hq i).2) _
  refine Collision.induced_le ?_
  intro X hx
  have hd := word_gap (repeated f n) (repeated g n) (δ := δ)
    (fun i => h ((order m n).get i)) X X hx
  rw [repeat_run, repeat_run, sub_self, Matrix.traceNorm_zero, add_zero, length_order] at hd
  exact hd

end Qatlib.Papers.RepeatedLind23.MainResults.FiniteRI
