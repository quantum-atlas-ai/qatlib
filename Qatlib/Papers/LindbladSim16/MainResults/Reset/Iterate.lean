/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Effective

@[expose] public section

/-!
# Accumulation for the equal-step reset model

A single bound on the entire unit ball gives a bound for each
prefix. We use the full diamond norm, with no factor of one half.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Reset

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults
open Qatlib.Papers.RepeatedLind23.MainResults.Collision

variable {D E : ℕ}

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-- Testing the diamond bound on a one-dimensional reference recovers
the uniform trace-norm bound without any dimension factor. -/
theorem test {T : Module.End ℂ (Operator D)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : finiteDiamondNorm T ≤ ENNReal.ofReal δ) (X : Operator D) :
    (T X).traceNorm ≤ δ * X.traceNorm := by
  let B := blank (0:Fin 1)
  have hb : IsDensityOperator B := blank_density _
  have hu := (finiteDiamondNorm_le_iff_uniform _ _ _ _ hδ).mp h 1 (X ⊗ₖ B)
  have hi : (tensorLeft T (X ⊗ₖ B)).traceRight = T X := by
    ext i j
    simp [tensorLeft,Matrix.traceRight,Matrix.kroneckerMap_apply,B,blank]
  have he := (discard_le _).trans hu
  rw [hi] at he
  exact he.trans (mul_le_mul_of_nonneg_left (append_le hb X) hδ)

/-- Induced trace-norm version of Lemma 4. -/
theorem local_induced [NeZero D] (b : Fin E) {H : Joint D E}
    (hH : H.IsHermitian) (hn : ‖H‖ = 1) :
    ∃ G : Operator D, G.IsHermitian ∧ ‖G‖ = 1 ∧ ∀ u : ℝ, 0 ≤ u →
      inducedOneNorm (stage b H u - closed G u) ≤ 4*u^2 := by
  obtain ⟨G,hG,hg,h⟩ := local_hamiltonian b hH hn.le
  refine ⟨G,hG,hg,fun u hu => induced_le fun X hX => ?_⟩
  exact (h u hu X).trans (mul_le_of_le_one_right (by positivity) hX)

theorem power_norm {G : Operator D} (hG : G.IsHermitian) (u : ℝ) (n : ℕ)
    (X : Operator D) : ((closed G u ^ n) X).traceNorm = X.traceNorm := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,closed_norm hG,ih]

theorem power_scalar {G : Operator D} (hG : G.IsHermitian) (u : ℝ) (n : ℕ) (c : ℂ) :
    (closed G u ^ n) (c • (1 : Operator D)) = c • (1 : Operator D) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,closed_scalar hG]

/-- A single normalized local generator approximates every prefix of
the reset process, with explicit error 4nδ² in induced trace norm. -/
theorem local_iterate [NeZero D] (b : Fin E) {H : Joint D E}
    (hH : H.IsHermitian) (hn : ‖H‖ ≤ 1) :
    ∃ G : Operator D, G.IsHermitian ∧ ‖G‖ = 1 ∧
      ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, ∀ X : Operator D,
        ((stage b H u ^ n) X - (closed G u ^ n) X).traceNorm ≤
        n*(4*u^2 * X.traceNorm) := by
  obtain ⟨G,hG,hg,h⟩ := local_hamiltonian b hH hn
  refine ⟨G,hG,hg,fun u hu n X => ?_⟩
  induction n with
  | zero => simp [Matrix.traceNorm_zero]
  | succ n ih =>
    have hb := h u hu ((closed G u ^ n) X)
    rw [power_norm hG] at hb
    rw [pow_succ',pow_succ' (closed G u),Module.End.mul_apply,Module.End.mul_apply]
    rw [show ∀ Y Z : Operator D,
      stage b H u Y - closed G u Z =
        stage b H u (Y-Z) + (stage b H u Z - closed G u Z) from by
          intro Y Z;rw [map_sub];abel]
    refine (Matrix.traceNorm_add_le _ _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((stage_le b hH u _).trans ih) hb

end Qatlib.Papers.LindbladSim16.MainResults.Reset
