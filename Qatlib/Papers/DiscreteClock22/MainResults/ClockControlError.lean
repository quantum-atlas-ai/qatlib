/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockNorm
public import Qatlib.Papers.DiscreteClock22.MainResults.GaussianMove

@[expose] public section

/-!
# Controlled evolution on a product clock state

For [DiscreteClock22], Lemma 7, the controlled gate applies a separate
system propagator at each clock index. The errors from using the central
propagator therefore combine in squared Euclidean norm with weights given
by the clock probabilities.
-/

set_option autoImplicit false

open Matrix Qatlib.Concepts.ReferenceError.RefTraceError
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]

/-- The squared product-state error equals the probability-weighted sum
of squared errors of the separate system evolutions. -/
theorem ctrl_error_sq (U : ZMod N → Matrix ι ι ℂ) (ψ : ι → ℂ)
    (u : ZMod N → ℂ) (c : ZMod N) :
    ‖clockState (fun j => clockControl U (fun t => u t • ψ) j -
      u j • (U c *ᵥ ψ))‖ ^ 2 =
      ∑ j, Complex.normSq (u j) * ‖WithLp.toLp 2 ((U j - U c) *ᵥ ψ)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : clockControl U (fun t => u t • ψ) j - u j • (U c *ᵥ ψ) =
      u j • ((U j - U c) *ᵥ ψ) := by
    rw [clockControl, Matrix.mulVec_smul, Matrix.sub_mulVec, smul_sub]
  change ‖WithLp.toLp 2 (clockControl U (fun t => u t • ψ) j -
    u j • (U c *ᵥ ψ))‖ ^ 2 = _
  rw [h, WithLp.toLp_smul, norm_smul, mul_pow, Complex.normSq_eq_norm_sq]

/-- Bounds on the difference of the actual sector propagators and the
central propagator yield a weighted operator norm certificate for the
Gaussian input from [DiscreteClock22], Eq. (47). -/
theorem gauss_ctrl_bound [DecidableEq ι] (U : ZMod N → Matrix ι ι ℂ) (ψ : ι → ℂ)
    (δ σ : ℝ) (c : ZMod N) (b : ZMod N → ℝ) (hb₀ : ∀ j, 0 ≤ b j)
    (hb : ∀ j, ‖U j - U c‖ ≤ b j) :
    ‖clockState (fun j => clockControl U (fun t => gaussState δ σ c t • ψ) j -
      gaussState δ σ c j • (U c *ᵥ ψ))‖ ^ 2 ≤
      (∑ j, Complex.normSq (gaussState δ σ c j) * b j ^ 2) *
        ‖WithLp.toLp 2 ψ‖ ^ 2 := by
  rw [ctrl_error_sq]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hb₀ j) (norm_nonneg _))).mpr
  exact (l2_norm_mulVec_fromVec_le (U j - U c) ψ).trans
    (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _))

/-- In the window decomposition of [DiscreteClock22], Lemma 7, the
out-of-window propagator error is discounted by the exact Gaussian tail mass. -/
theorem gauss_ctrl_window [DecidableEq ι] (U : ZMod N → Matrix ι ι ℂ)
    (ψ : ι → ℂ) (δ σ : ℝ) (c : ZMod N) (S : Finset (ZMod N)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnear : ∀ j ∈ S, ‖U j - U c‖ ≤ a) (hfar : ∀ j ∉ S, ‖U j - U c‖ ≤ b) :
    ‖clockState (fun j => clockControl U (fun t => gaussState δ σ c t • ψ) j -
      gaussState δ σ c j • (U c *ᵥ ψ))‖ ^ 2 ≤
      (a ^ 2 + (∑ j ∈ Sᶜ, Complex.normSq (gaussState δ σ c j)) * b ^ 2) *
        ‖WithLp.toLp 2 ψ‖ ^ 2 := by
  classical
  let w (j : ZMod N) := Complex.normSq (gaussState δ σ c j)
  let budget (j : ZMod N) := if j ∈ S then a else b
  have hbudget (j : ZMod N) : 0 ≤ budget j := by
    unfold budget
    split
    · exact ha
    · exact hb
  have hU (j : ZMod N) : ‖U j - U c‖ ≤ budget j := by
    unfold budget
    split
    · exact hnear j (by assumption)
    · exact hfar j (by assumption)
  apply (gauss_ctrl_bound U ψ δ σ c budget hbudget hU).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (∑ j, w j * budget j ^ 2) ≤ a ^ 2 + (∑ j ∈ Sᶜ, w j) * b ^ 2
  rw [← Finset.sum_add_sum_compl S (fun j => w j * budget j ^ 2)]
  have hleft : (∑ j ∈ S, w j * budget j ^ 2) ≤ a ^ 2 := by
    calc
      _ = (∑ j ∈ S, w j) * a ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => by simp [budget, hj]
      _ ≤ 1 * a ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← gauss_state_norm δ σ c]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun j _ _ => Complex.normSq_nonneg (gaussState δ σ c j))
      _ = _ := one_mul _
  have hright : (∑ j ∈ Sᶜ, w j * budget j ^ 2) = (∑ j ∈ Sᶜ, w j) * b ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by simp [budget, Finset.mem_compl.mp hj]
  rw [hright]
  exact add_le_add hleft le_rfl

end Qatlib.Papers.DiscreteClock22.MainResults
