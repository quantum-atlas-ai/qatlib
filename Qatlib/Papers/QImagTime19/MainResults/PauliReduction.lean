/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliWords
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real QITE fits use only odd-Y generators

For the Pauli model of Eqs. (7)–(14) of [QImagTime19], conjugation
splits the real normal matrix into two parity blocks. The block with
even Y parity has zero right side for real inputs and real filters.
Deleting those coefficients gives a minimizer for the original loss
even if the Gram matrix is singular.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliReduction

open Matrix PauliWords RealFit FitDirection
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] {d : ℕ}

/-- Real coefficients in the computational basis. -/
def RealState (ψ : State I) : Prop := ∀ x, star (amp ψ x) = amp ψ x

private theorem scaled_action (A : Matrix I I ℂ) (z : ℂ)
    (h : ∀ i j, star (A i j) = z * A i j) {ψ : State I} (hψ : RealState ψ)
    (x : I) : star (amp (act A ψ) x) = z * amp (act A ψ) x := by
  change star (∑ i, A x i * amp ψ i) = z * ∑ i, A x i * amp ψ i
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul, h, hψ]
  ring

/-- A real matrix exponential preserves real amplitudes. -/
theorem filter_real [DecidableEq I] {H : Matrix I I ℂ}
    (hH : ∀ i j, star (H i j) = H i j) {ψ : State I} (hψ : RealState ψ) (τ : ℝ) :
    RealState (imaginaryStep H τ ψ) := by
  let A := (-τ) • H
  let B := NormedSpace.exp A
  have he : Aᴴ = Aᵀ := by
    ext i j
    simp [A, hH]
  have hc : Bᴴ = Bᵀ := by rw [show B = _ from rfl, ← exp_conjTranspose, he, exp_transpose]
  have hb (i j : I) : star (B i j) = (1:ℂ) * B i j := by
    rw [one_mul]
    exact congrArg (fun M => M j i) hc
  have hr (x : I) : star (amp (act B ψ) x) = amp (act B ψ) x := by
    simpa only [one_mul] using scaled_action B _ hb hψ x
  intro x
  change star ((‖act B ψ‖ : ℂ)⁻¹ * amp (act B ψ) x) =
    (‖act B ψ‖ : ℂ)⁻¹ * amp (act B ψ) x
  rw [star_mul, hr]
  simp [mul_comm]

/-- The normalized difference quotient in Eq. (8) is real for real data. -/
theorem displacement_real [DecidableEq I] {H : Matrix I I ℂ}
    (hH : ∀ i j, star (H i j) = H i j) {ψ : State I} (hψ : RealState ψ) (τ : ℝ) :
    RealState (displacement ψ H τ) := by
  intro x
  change star ((τ : ℂ)⁻¹ * (amp (imaginaryStep H τ ψ) x - amp ψ x)) =
    (τ : ℂ)⁻¹ * (amp (imaginaryStep H τ ψ) x - amp ψ x)
  rw [star_mul, star_sub, filter_real hH hψ, hψ]
  simp [mul_comm]

private theorem cross_star {u v : State I} {x y : ℂ}
    (hu : ∀ i, star (amp u i) = x * amp u i)
    (hv : ∀ i, star (amp v i) = y * amp v i) :
    star (inner ℂ u v) = star x * y * inner ℂ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change star (∑ i, amp v i * star (amp u i)) =
    star x * y * ∑ i, amp v i * star (amp u i)
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := congrArg star (hu i)
  rw [star_mul] at hc
  rw [star_mul, hv, hc]
  ring

/-- An even number of Y factors forces the right side to vanish. -/
theorem even_rhs {ψ Δ : State (Basis d)} (hψ : RealState ψ) (hΔ : RealState Δ)
    {w : Word d} (hw : w ∉ active d) : rhs op ψ Δ w = 0 := by
  have hs : star (inner ℂ (act (op w) ψ) Δ) = inner ℂ (act (op w) ψ) Δ := by
    have hv (i) : star (amp Δ i) = (1:ℂ) * amp Δ i := by rw [hΔ, one_mul]
    simpa only [ite_eq_right hw, star_one, mul_one, one_mul] using
      cross_star (scaled_action (op w) _ (op_star w) hψ) hv
  have hi := congrArg Complex.im hs
  change -(inner ℂ (act (op w) ψ) Δ).im = (inner ℂ (act (op w) ψ) Δ).im at hi
  unfold rhs
  linarith

/-- The symmetrized Gram matrix couples no even word to an odd word. -/
theorem mixed_zero {ψ : State (Basis d)} (hψ : RealState ψ)
    {v w : Word d} (hv : v ∈ active d) (hw : w ∉ active d) :
    system op ψ v w = 0 ∧ system op ψ w v = 0 := by
  have hs : star (inner ℂ (act (op v) ψ) (act (op w) ψ)) =
      -inner ℂ (act (op v) ψ) (act (op w) ψ) := by
    simpa only [ite_eq_left hv, ite_eq_right hw, star_neg, star_one, mul_one, neg_one_mul]
      using cross_star (scaled_action (op v) _ (op_star v) hψ)
        (scaled_action (op w) _ (op_star w) hψ)
  have hr := congrArg Complex.re hs
  change (inner ℂ (act (op v) ψ) (act (op w) ψ)).re =
    -(inner ℂ (act (op v) ψ) (act (op w) ψ)).re at hr
  have he : (inner ℂ (act (op w) ψ) (act (op v) ψ)).re =
      (inner ℂ (act (op v) ψ) (act (op w) ψ)).re := inner_re_symm (𝕜 := ℂ) _ _
  simp only [system, RealFit.gram, Matrix.of_apply]
  constructor <;> linarith

/-- Restrict a coefficient vector to the odd-Y subfamily. -/
def trim (a : Word d → ℝ) (w : Word d) : ℝ := if w ∈ active d then a w else 0

/-- Any solution of the real system can be trimmed to odd parity
without changing the optimal residual. -/
theorem trim_solves {ψ Δ : State (Basis d)} (hψ : RealState ψ) (hΔ : RealState Δ)
    {a : Word d → ℝ} (ha : system op ψ *ᵥ a = rhs op ψ Δ) :
    system op ψ *ᵥ trim a = rhs op ψ Δ := by
  funext i
  by_cases hi : i ∈ active d
  · rw [← ha]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ active d
    · simp [trim,hj]
    · simp only [(mixed_zero hψ hi hj).1, zero_mul]
  · rw [even_rhs hψ hΔ hi]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ active d
    · simp only [(mixed_zero hψ hj hi).2, zero_mul]
    · simp [trim,hj]

/-- The full problem has a minimizer supported on the counted family
for a genuine normalized imaginary-time step of any real filter. -/
theorem real_fit {H : Matrix (Basis d) (Basis d) ℂ}
    (hH : ∀ i j, star (H i j) = H i j) {ψ : State (Basis d)} (hψ : RealState ψ) (τ : ℝ) :
    let Δ := displacement ψ H τ
    ∃ a : Word d → ℝ, (∀ w, w ∉ active d → a w = 0) ∧
      (∀ b, loss op ψ Δ a ≤ loss op ψ Δ b) ∧
      (active d).card = 2^d * (2^d - 1) / 2 := by
  intro Δ
  obtain ⟨a,ha⟩ := solvable op ψ Δ
  exact ⟨trim a,fun w hw => ite_eq_right hw,
    (minimizer_iff _ _ _ _).mpr (trim_solves hψ (displacement_real hH hψ τ) ha),
    PauliWords.count _⟩

end Qatlib.Papers.QImagTime19.MainResults.PauliReduction
