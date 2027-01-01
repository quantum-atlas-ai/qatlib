/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.SpectralITE
import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.GeneralTrotterOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Nonuniqueness of a smooth implementing unitary

In the proof of Proposition 4 on p. 14 of arXiv:2412.04554v2,
smoothness is invoked to claim uniqueness of the implementing unitary.
For a stationary ground eigenvector, arbitrary phase motion on its
orthogonal complement is invisible. Both paths below start at the
identity. The density initial value problem remains unique.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.UnitaryLift

open Matrix
open scoped Matrix.Norms.L2Operator ContDiff
open Qatlib.Concepts.ImaginaryFlow.Normalize
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Papers.RiemannQITE25.MainResults.PureFlow
open Qatlib.Papers.ImagDBrak24.MainResults.SpectralITE
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Two distinct eigenvalues, with the reference vector in the ground space. -/
def levels (i : Fin 2) : ℝ := if i = 0 then 0 else 1

private theorem fixed (t : ℝ) :
    (trajectory (diagHam levels) (WithLp.toLp 2 (basisVec 0)) t).ofLp = basisVec 0 := by
  have hr : rawState (diagHam levels) (WithLp.toLp 2 (basisVec 0)) t =
      WithLp.toLp 2 (basisVec 0) := by
    apply WithLp.ofLp_injective 2
    funext i
    rw [raw_component]
    by_cases h : i = 0 <;> simp [levels, h, basisVec]
  have hn : ‖WithLp.toLp 2 (basisVec (0 : Fin 2))‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp
      ((isState_iff_normalized _).mp (normSq_basisVec _))
  rw [trajectory, hr, normalized, hn, inv_one, one_smul]

/-- Two distinct smooth unitary paths, both initialized at the identity,
implement the very same normalized exponential on the same state. -/
theorem smooth_lifts_not_unique :
    let H := diagHam levels
    let ψ := basisVec (0 : Fin 2)
    ∃ U V : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧ U 0 = 1 ∧ V 0 = 1 ∧ U Real.pi ≠ V Real.pi ∧
      ∀ t : ℝ, U t ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V t ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        U t *ᵥ ψ = (trajectory H (WithLp.toLp 2 ψ) t).ofLp ∧ V t *ᵥ ψ = U t *ᵥ ψ := by
  intro H ψ
  refine ⟨fun _ => 1, unitaryEvolve H, contDiff_const, ?_, rfl, ?_, ?_, ?_⟩
  · have he : unitaryEvolve H =
        fun t : ℝ => NormedSpace.exp (t • (Complex.I • H)) := by
      funext t
      rw [unitaryEvolve, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      rfl
    rw [he]
    exact trotter_exp_contDiff _
  · simp [unitaryEvolve]
  · intro he
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ =>
      (A *ᵥ basisVec (1 : Fin 2)) 1) he
    dsimp only [H] at h
    rw [one_mulVec, diagonal_unitary_evolve_mul_vec] at h
    norm_num [levels, basisVec, Complex.exp_pi_mul_I] at h
  · intro t
    refine ⟨one_mem _, unitaryEvolve_unitary (diagHam_hermitian _) _,
      (one_mulVec _).trans (fixed t).symm, ?_⟩
    funext i
    dsimp only [H, ψ]
    rw [one_mulVec, diagonal_unitary_evolve_mul_vec]
    by_cases h : i = 0 <;> simp [basisVec, levels, h]

end Qatlib.Papers.ImagDBrak24.MainResults.UnitaryLift
