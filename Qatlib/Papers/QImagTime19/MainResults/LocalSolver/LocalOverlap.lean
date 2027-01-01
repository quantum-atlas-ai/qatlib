/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PolarGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The complete local objective and the normalized physical step

The density matrix used to *choose* a unitary retains the sites on
which that unitary acts. This is the opposite side of the cut from
the marginal used to *certify* the approximation in Eq. (31) of
arXiv:1901.07653v3. The following identities use the exact exponential
filter and the full Euclidean state error, including its global phase.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

universe u
variable {ι E D : Type u} [Fintype ι] [Fintype E] [Fintype D]

/-- Retain the update domain and trace out its environment. -/
def density (e : ι ≃ E × D) (ψ : State ι) : Matrix D D ℂ :=
  FilterIdentity.marginal (e.trans (Equiv.prodComm E D)) ψ

/-- Every domain test can be evaluated from this one local matrix. -/
theorem density_test [DecidableEq E] (e : ι ≃ E × D) (A : Matrix D D ℂ) (ψ : State ι) :
    (A * density e ψ).trace = inner ℂ ψ (act (lift e A) ψ) := by
  rw [density, FilterIdentity.test]
  rfl

variable [DecidableEq ι] [DecidableEq E] [DecidableEq D]

/-- Normalization obtained without access to any outside amplitudes. -/
def normalizer (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) : ℝ :=
  Real.sqrt (effect H τ * ρ).trace.re

/-- The trace in the local denominator is the true squared norm. -/
theorem density_weight (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ) (ψ : State ι) :
    (effect H τ * density e ψ).trace = (weight (lift e H) τ ψ : ℂ) := by
  rw [density_test, ← effect_lift, FilterIdentity.weight_eq]

/-- The local expression equals the ordinary post-filter norm. -/
theorem normalizer_eq (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ) (ψ : State ι) :
    normalizer H τ (density e ψ) = ‖act (filterOp (lift e H) τ) ψ‖ := by
  rw [normalizer, density_weight, Complex.ofReal_re, weight, Real.sqrt_sq (norm_nonneg _)]

/-- No positive lower eigenvalue of the local density is needed. -/
theorem normalizer_pos (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) : 0 < normalizer H τ (density e ψ) := by
  rw [normalizer, density_weight, Complex.ofReal_re]
  exact Real.sqrt_pos.mpr (weight_pos _ _ hψ)

/-- The overlap with every candidate gate, expressed in the domain
coordinates alone. In the input convention it is `tr(U ρ Fᴴ)/‖Fψ‖`. -/
theorem overlap (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ)
    (ψ : State ι) (U : Matrix D D ℂ) :
    inner ℂ (imaginaryStep (lift e H) τ ψ) (act (lift e U) ψ) =
      (U * cross H τ (density e ψ)).trace / (normalizer H τ (density e ψ) : ℂ) := by
  change inner ℂ (normalize (act (filterOp (lift e H) τ) ψ)) _ = _
  rw [normalize, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    normalizer_eq, FilterIdentity.move, ← act_mul, filter_lift, lift_adjoint, lift_mul,
    ← density_test, cross, ← Matrix.mul_assoc U, Matrix.trace_mul_cycle U]
  rw [Matrix.mul_assoc, div_eq_inv_mul]

variable [Nonempty ι]

/-- Squared state error as a function of local data, with no choice
of purification or identity on an auxiliary register in the formula. -/
theorem error_sq (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) (U : Matrix.unitaryGroup D ℂ) :
    ‖imaginaryStep (lift e H) τ ψ - act (lift e U.val) ψ‖^2 =
      2 - 2 * (score H τ (density e ψ) U / normalizer H τ (density e ψ)) := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_imaginaryStep_eq_one hψ,
    norm_act_unitary (lift_unitary _ U.property), hψ, overlap, score,
    show RCLike.re (K := ℂ) = Complex.re from rfl, Complex.div_ofReal_re]
  ring

/-- The chosen domain gate minimizes actual post-step Euclidean error
among all gates acting on this domain. -/
theorem optimal (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) {V : Matrix ι ι ℂ} (hV : LocalUnitary e V) :
    ‖imaginaryStep (lift e H) τ ψ - act (lift e (gate H τ (density e ψ)).val) ψ‖ ≤
      ‖imaginaryStep (lift e H) τ ψ - act V ψ‖ := by
  obtain ⟨U, hu, rfl⟩ := hV
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [error_sq e H τ hψ, error_sq e H τ hψ ⟨U, hu⟩]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (score_le _ _ _ _) (normalizer_pos _ _ _ hψ).le)
    (by norm_num)) _

/-- The same local gate realizes the fixed-register alignment bound
from the outside marginal in Eq. (31). -/
theorem outside_certificate (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    let φ := imaginaryStep (lift e H) τ ψ
    ‖φ - act (lift e (gate H τ (density e ψ)).val) ψ‖^2 ≤
      traceDist (FilterIdentity.marginal e φ) (FilterIdentity.marginal e ψ) := by
  obtain ⟨U, hu, _, hb⟩ := RegisterAlignment.align e
    (norm_imaginaryStep_eq_one (H := lift e H) (Δτ := τ) hψ) hψ
  exact (pow_le_pow_left₀ (norm_nonneg _) (optimal e H τ hψ hu) 2).trans hb

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
