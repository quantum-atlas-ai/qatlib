/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.DenseInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cost of the local QITE fit from Pauli moments

Starting with one moment per Pauli word, the local term, its filter
matrix and the step size, compute both the minimum-norm coefficients
and the Hermitian generator. The bound counts exact real arithmetic,
comparisons and square roots. It excludes producing the input moments,
evaluating the supplied matrix exponential and compiling the final pulse.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.DenseBudget

open Matrix DenseElimination DenseInputs PauliTable LocalSolver FilterScale

variable {N : ℕ} (T : Finset (Fin N)) (rule : FitRule)
  (H F : Matrix (Space T) (Space T) ℂ) (τ : ℝ)

/-- Share the Pauli table between the reconstruction, the dense
normal equations and the final synthesis. -/
def evaluate (a : Label T → ℂ) : Run ((Label T → ℝ) × Matrix (Space T) (Space T) ℂ) :=
  (words T).bind fun P =>
  (read T P a).bind fun ρ =>
  (prediction rule H F τ).bind fun X =>
  (scale F ρ X).bind fun Y =>
  (AssembleFit.evaluate P ρ Y).bind fun b =>
  (combine P (fun w => (b w : ℂ))).bind fun A => ⟨(b,A),0⟩

/-- The output pair on exact local data, without a full-rank hypothesis. -/
theorem evaluate_value (ρ : Matrix (Space T) (Space T) ℂ) :
    let b := LocalSystem.solution T ρ (scaledTarget H τ ρ (rule.input H τ))
    (evaluate T rule H (filterOp H τ) τ (moments T ρ)).value =
      (b, FitDirection.generator (test T) b) := by
  simp only [evaluate, Run.bind, words_value, read_value, recovery, prediction_value,
    scale_value, AssembleFit.evaluate_value, combine_value, FitDirection.generator]

private theorem arithmetic (q : ℕ) :
    let d := 2^q
    let p := 4^q
    p * (d * (d * (6*q))) + (q + (p * 6 + d * (d * (8*p))) +
      (1 + d * (d * 4) + (8*d^3 + 11*d^2 + 2*d + 2 +
      (AssembleFit.bound d p + (d * (d * (8*p)) + 0))))) ≤ 128 * 64^q := by
  intro d p
  have hp : p = d^2 := by rw [show p = (2^2)^q from rfl, ← pow_mul, mul_comm, pow_mul]
  have he : 64^q = d^6 := by rw [show 64 = 2^6 from rfl, ← pow_mul, mul_comm, pow_mul]
  have hq : q ≤ d := (Nat.lt_two_pow_self).le
  have hd : 1 ≤ d := Nat.one_le_two_pow
  rw [hp,he]
  unfold AssembleFit.bound
  have hmono (i : ℕ) (hi : i ≤ 6) : d^i ≤ d^6 := Nat.pow_le_pow_right hd hi
  have h1 : d ≤ d^6 := by simpa using hmono 1 (by decide)
  have h2 : 1 ≤ d^6 := hd.trans h1
  have h3 := Nat.mul_le_mul_left (6*d^4) hq
  linarith only [h1,h2,h3,hq,hmono 2 (by decide),hmono 3 (by decide),
    hmono 4 (by decide),hmono 5 (by decide)]

/-- All stages, including a possibly rank-deficient solve. -/
theorem evaluate_work (a : Label T → ℂ) :
    (evaluate T rule H F τ a).work ≤ 128 * 64^T.card := by
  simp only [evaluate, Run.bind, words_work, read_work, scale_work, combine_work]
  have h := arithmetic T.card
  have hi : Fintype.card (Space T) = 2^T.card := by simp [Space]
  rw [← hi, ← entries] at h ⊢
  refine le_trans ?_ h
  refine Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add
    (prediction_work rule H F τ) (Nat.add_le_add le_rfl (Nat.add_le_add ?_ le_rfl))))
  exact AssembleFit.evaluate_work _ _ _

end Qatlib.Papers.QImagTime19.MainResults.Resource.DenseBudget
