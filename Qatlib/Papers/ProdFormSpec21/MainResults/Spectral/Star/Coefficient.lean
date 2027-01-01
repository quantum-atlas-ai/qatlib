/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Displacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A growing-support obstruction to an extensive-norm interpretation of Lemma 3

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

open Filter

/-- The star uses one central site and r sites in each bank. -/
def size (r : ℕ) := r+r+1

/-- The system size lies between twice and three times the bank size. -/
theorem size_bounds (hr : 0 < r) : 2*(r:ℝ) ≤ size r ∧ (size r:ℝ) ≤ 3*r := by
  unfold size
  have hx : (1:ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  constructor <;> linarith

/-- For any multiplicative constant, the quadratic-in-size coefficient
in (19) is eventually strictly smaller than the actual lower bound.
The spectral lower bound in this comparison is 1/4. -/
theorem coefficient (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ r : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      C*(size r:ℝ)^2*δ^2*max 1 (1/(1/4:ℝ)^2) < (r:ℝ)^3*δ^2/16 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2304*C)
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with r hx hr
  intro δ hδ
  have ht := hn.trans_le (Nat.cast_le.mpr hx)
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) (size_bounds hr).2 2
  have hu := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*δ^2)
  have hv := mul_lt_mul_of_pos_right ht (by positivity : 0 < (r:ℝ)^2*δ^2)
  rw [show max 1 (1/(1/4:ℝ)^2) = 16 by norm_num]
  linarith only [hu, hv]

/-- Quantitative failure for every candidate principal energy in every
sufficiently large example, on a full punctured interval of step sizes. -/
theorem uniform_failure (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ r : ℕ in atTop, ∀ D : ℕ, ∀ σ : Fin D ≃ (Fin (r+r+1) → Bool),
      ∀ δ : ℝ, 0 < δ → r*δ ≤ 1/4 →
      ∀ A, ∀ h : Effective (productStep δ (labelledLayers (term σ) (rows r))) A δ,
      ∀ j, C*(size r:ℝ)^2*δ^2*max 1 (1/(1/4:ℝ)^2) <
        |h.1.eigenvalues j - target r| := by
  filter_upwards [coefficient C hc, eventually_ge_atTop 1] with r hh hr
  intro D σ δ hδ hx A h j
  exact (hh δ hδ).trans_le (all_levels hr hδ hx h j)

/-- There are positive test steps below every fixed multiple of the gap over
system size. In particular the preceding failure is not vacuous at this scale. -/
theorem test_step (hr : 0 < r) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ c*(1/4)/(size r:ℝ) ∧ r*δ ≤ 1/4 := by
  have hp : 0 < (size r:ℝ) := by unfold size; positivity
  let δ := min (c*(1/4)/(size r:ℝ)) ((1/4)/r)
  refine ⟨δ, by unfold δ; positivity, min_le_left _ _, ?_⟩
  exact (le_div_iff₀' (by positivity : 0 < (r:ℝ))).mp (min_le_right _ _)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
