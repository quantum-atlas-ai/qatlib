/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.Word
public import Qatlib.Papers.RiemannQITE25.MainResults.ProductOrder
public import Qatlib.Papers.RiemannQITE25.MainResults.ProjectorPhase
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# Executed preparation words and product approximations

In Equations (10)–(14) of arXiv:2504.01065v1 the last phase is
negative in the four-factor product and positive in the six-factor
product. We track each scalar explicitly at every step of the
respective recursion. This lets the operator error estimates apply
to the actual outputs, with the phase aligned before subtraction.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ProductConnection

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
open Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion (outer)
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open Qatlib.Papers.RiemannQITE25.MainResults.ProjectorPhase
open Qatlib.Papers.RiemannQITE25.MainResults.ProductOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
  (hH : H.IsHermitian) (z : ι) (U : Matrix.unitaryGroup ι ℂ)

/-- Output of the literal word at level `k` on the chosen reference address. -/
def output (step : ℝ → List (Gate ℝ) → List (Gate ℝ)) (s : ℕ → ℝ) (k : ℕ) : QState ι :=
  (execute hH z U (prepareWord step s k)).val *ᵥ Pi.single z 1

/-- Every recursion level prepares a unit vector, irrespective of the signed pulses. -/
theorem output_normalized (step : ℝ → List (Gate ℝ) → List (Gate ℝ)) (s : ℕ → ℝ) (k : ℕ) :
    Normalized (output hH z U step s k) := by
  have he : Pi.single z (1 : ℂ) = Ket z := by
    funext i
    simp [Pi.single_apply, Qatlib.Foundations.PureStateMath.Ket]
  unfold output
  rw [he]
  exact normalized_applyGate (execute hH z U (prepareWord step s k)).property (normalized_ket z)

/-- The four-factor product on the current state equals the executed
next state times its negative phase, with identical downstream statistics. -/
theorem group_output (s : ℕ → ℝ) (k : ℕ) :
    let v := output hH z U gcStep s
    let y := groupProduct H (outer (v k)) (s k) *ᵥ v k
    y = Complex.exp (-((Real.sqrt (s k) : ℂ) * Complex.I)) • v (k + 1) ∧
      ∀ V : Matrix ι ι ℂ, outer (V *ᵥ y) = outer (V *ᵥ v (k + 1)) ∧
        ∀ i, BornProb (V *ᵥ y) i = BornProb (V *ᵥ v (k + 1)) i := by
  dsimp only [output]
  rw [gc_word_state]
  exact group_commutator_step H (output_normalized hH z U gcStep s k) (s k)

/-- The higher-order product carries the opposite sign in its final
rotation. Its downstream density matrix and probabilities are unchanged. -/
theorem higher_output (s : ℕ → ℝ) (k : ℕ) :
    let v := output hH z U (higherStep golden) s
    let y := higherProduct H (outer (v k)) (s k) *ᵥ v k
    y = Complex.exp ((Real.sqrt (s k) : ℂ) * Complex.I) • v (k + 1) ∧
      ∀ V : Matrix ι ι ℂ, outer (V *ᵥ y) = outer (V *ᵥ v (k + 1)) ∧
        ∀ i, BornProb (V *ᵥ y) i = BornProb (V *ᵥ v (k + 1)) i := by
  intro v y
  have he : y = Complex.exp ((Real.sqrt (s k) : ℂ) * Complex.I) • v (k + 1) := by
    have hn : Normalized (v k) := output_normalized hH z U _ _ _
    dsimp only [y, higherProduct]
    rw [← mulVec_mulVec, projector_exp_mulVec hn, mulVec_smul]
    dsimp only [v, output]
    rw [higher_word_matrix]
    simp only [pulse_matrix, mulVec_mulVec]
  refine ⟨he, fun V => ?_⟩
  rw [he, mulVec_smul]
  exact phase_invariance (Complex.norm_exp_ofReal_mul_I _) _

private theorem transfer {ψ v : QState ι} {A B : Matrix ι ι ℂ}
    (hn : Normalized ψ) (hv : A *ᵥ ψ = v) :
    ‖WithLp.toLp 2 (v - B *ᵥ ψ)‖ ≤ ‖A - B‖ := by
  have h := Matrix.l2_opNorm_mulVec (A - B) (WithLp.toLp 2 ψ)
  have hu : ‖WithLp.toLp 2 ψ‖ = 1 :=
    (BornBridge.normalized_iff_norm_toEuclidean_fromVec _).mp hn
  rw [hu, mul_one, Matrix.sub_mulVec] at h
  rw [← hv]
  exact h

/-- The generator frozen at a normalized state produces the reference
vector against which the local product approximation is measured. -/
def frozen (H : Matrix ι ι ℂ) (ψ : QState ι) (s : ℝ) : QState ι :=
  exp ((-s) • (H * outer ψ - outer ψ * H)) *ᵥ ψ

/-- Actual group-commutator word output error at any step in `[0,1]`. -/
theorem group_output_error (s : ℕ → ℝ) (k : ℕ) (hs : s k ∈ Set.Icc (0 : ℝ) 1) :
    let v := output hH z U gcStep s
    let P := outer (v k)
    let M := 2 * (‖H‖ + ‖P‖)
    let D := ‖H * P - P * H‖
    let c := Complex.exp (-((Real.sqrt (s k) : ℂ) * Complex.I))
    ‖WithLp.toLp 2 (c • v (k + 1) - frozen H (v k) (s k))‖ ≤
      (Real.exp M * M ^ 3 / 6 + Real.exp D * D ^ 2 / 2) * s k ^ ((3 : ℝ) / 2) := by
  intro v P M D c
  exact (transfer (output_normalized hH z U gcStep s k) (group_output hH z U s k).1).trans
    (group_error H P hs.1 hs.2)

/-- The same comparison for the higher-order word has a quadratic bound. -/
theorem higher_output_error (s : ℕ → ℝ) (k : ℕ) (hs : s k ∈ Set.Icc (0 : ℝ) 1) :
    let v := output hH z U (higherStep golden) s
    let P := outer (v k)
    let M := 2 * (‖H‖ + (1 + golden) * ‖P‖)
    let D := ‖H * P - P * H‖
    let c := Complex.exp ((Real.sqrt (s k) : ℂ) * Complex.I)
    ‖WithLp.toLp 2 (c • v (k + 1) - frozen H (v k) (s k))‖ ≤
      (Real.exp M * M ^ 4 / 24 + Real.exp D * D ^ 2 / 2) * s k ^ 2 := by
  intro v P M D c
  exact (transfer (output_normalized hH z U (higherStep golden) s k)
    (higher_output hH z U s k).1).trans (higher_error H P hs.1 hs.2)

end Qatlib.Papers.RiemannQITE25.MainResults.ProductConnection
