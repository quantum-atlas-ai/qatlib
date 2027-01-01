/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.MettsColumns

/-!
# Born transitions of the ideal QMETTS chain

A complete measurement in basis V after a half-time filter on column i
of U transports the equilibrium law for U to the law for V. This
allows alternating bases as in arXiv:1901.07653v3, p. 13. The chain
starts in equilibrium here. No assertion about mixing is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.MettsChain

open Matrix FilterScale MettsColumns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H U V : Matrix ι ι ℂ}

/-- Born probability for the complete label j after changing from U to V. -/
def transition (H : Matrix ι ι ℂ) (β : ℝ) (U V : Matrix ι ι ℂ) (i j : ι) : ℝ :=
  ‖amp (act Vᴴ (sample H β U i)) j‖ ^ 2

/-- No Born probability is negative. -/
theorem nonneg (H : Matrix ι ι ℂ) (β : ℝ) (U V : Matrix ι ι ℂ) (i j : ι) :
    0 ≤ transition H β U V i j := sq_nonneg _

/-- Each row is normalized, even if the input preparation has zero overlap
with some of the output columns. -/
theorem stochastic (H : Matrix ι ι ℂ) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ)
    (hV : V ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ j, transition H β U V i j = 1 := by
  have : Nonempty ι := ⟨i⟩
  have hv : Vᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem hV
  have hn := (norm_act_unitary hv _).trans (sample_norm H β hU i)
  rw [← one_pow 2, ← hn, EuclideanSpace.norm_sq_eq]
  rfl

/-- Multiplying by the incoming weight cancels the normalization and gives
the squared modulus of the corresponding half-time matrix element. -/
theorem joint (H : Matrix ι ι ℂ) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ)
    (V : Matrix ι ι ℂ) (i j : ι) :
    mass H β U i * transition H β U V i j =
      ‖(Vᴴ * (filterOp H (β / 2) * U)) j i‖ ^ 2 := by
  let x := act (filterOp H (β / 2)) (vector U i)
  have hx : 0 < ‖x‖ := by
    have hp : 0 < ‖x‖ ^ 2 := mass_pos H β hU i
    nlinarith [norm_nonneg x]
  have ha : (Vᴴ * (filterOp H (β / 2) * U)) j i = amp (act Vᴴ x) j := by
    rw [show x = _ from (vector_mul _ _ i).symm, ← vector_mul]
    rfl
  rw [transition, ha, show sample H β U i = normalize x from rfl, normalize, act_smul]
  change ‖x‖ ^ 2 * ‖(‖x‖ : ℂ)⁻¹ * amp (act Vᴴ x) j‖ ^ 2 = _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
  field_simp

/-- Detailed balance with the reverse change of measurement basis. -/
theorem balance (hH : H.IsHermitian) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ)
    (hV : V ∈ unitaryGroup ι ℂ) (i j : ι) :
    law H β U i * transition H β U V i j = law H β V j * transition H β V U j i := by
  rw [law, law, div_mul_eq_mul_div, div_mul_eq_mul_div, joint H β hU, joint H β hV]
  have ht : (Vᴴ * (filterOp H (β / 2) * U))ᴴ = Uᴴ * (filterOp H (β / 2) * V) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (QLanczosBound.Trajectory.hermitian hH _).eq, Matrix.mul_assoc]
  rw [← ht, Matrix.conjTranspose_apply, norm_star]

/-- A full basis measurement transports one equilibrium law to the next. -/
theorem transport (hH : H.IsHermitian) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ)
    (hV : V ∈ unitaryGroup ι ℂ) (j : ι) :
    ∑ i, law H β U i * transition H β U V i j = law H β V j := by
  simp_rw [balance hH β hU hV]
  rw [← Finset.mul_sum, stochastic H β hV hU j, mul_one]

/-- Distribution at step k of the actual Born chain, starting in equilibrium
and using the specified preparation and measurement bases in order. -/
def run (H : Matrix ι ι ℂ) (β : ℝ) (B : ℕ → Matrix ι ι ℂ) : ℕ → ι → ℝ
  | 0 => law H β (B 0)
  | k + 1 => fun j => ∑ i, run H β B k i * transition H β (B k) (B (k + 1)) i j

/-- Any sequence of orthonormal bases, including alternation, preserves the
correct law for the current basis. -/
theorem equilibrium (hH : H.IsHermitian) (β : ℝ) {B : ℕ → Matrix ι ι ℂ}
    (hB : ∀ k, B k ∈ unitaryGroup ι ℂ) (k : ℕ) :
    run H β B k = law H β (B k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    rw [run, ih]
    exact transport hH β (hB k) (hB (k + 1)) j

/-- At every such step the ensemble measurement has the Gibbs expectation. -/
theorem gibbs (hH : H.IsHermitian) (β : ℝ) {B : ℕ → Matrix ι ι ℂ}
    (hB : ∀ k, B k ∈ unitaryGroup ι ℂ) (k : ℕ) (A : Matrix ι ι ℂ) :
    ∑ i, (run H β B k i : ℂ) * inner ℂ (sample H β (B k) i)
      (act A (sample H β (B k) i)) = thermal H β A := by
  rw [equilibrium hH β hB]
  exact ensemble hH β (hB k) A

end Qatlib.Papers.QImagTime19.MainResults.MettsChain
