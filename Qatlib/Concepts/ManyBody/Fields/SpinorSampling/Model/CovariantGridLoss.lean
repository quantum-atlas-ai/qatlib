/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Qatlib.Concepts.ManyBody.Fields.SpinorSampling.Model.RegularizedLossAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariant loss of a spinor field

A spinor is a complex Euclidean two-vector. The current, Hopf coordinates and covariant
residual use the conventions of [Su2024SCWF], Equations (1)–(5) and (8).
The grid stencil uses a forward permutation and its inverse in each direction. The same
loss can also be evaluated on sampled continuous derivatives. Comparing these evaluations
requires a derivative error bound; comparison with a continuous integral additionally
requires a quadrature estimate.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace Qatlib.Concepts.SpinorSampling.Model

/-- The two complex components with their Euclidean inner product. -/
abbrev Spinor := EuclideanSpace ℂ Bool

/-- A spinor field with unit Euclidean norm at each site. -/
structure UnitSpinorField (S : Type*) where
  /-- The spinor at each site. -/
  value : S → Spinor
  /-- Local normalization, irrespective of the number of sites. -/
  unit : ∀ x, ‖value x‖ = 1

noncomputable section

/-- The real current per unit physical scale in the direction of a supplied derivative. -/
def current (z v : Spinor) : ℝ := (⟪z, v⟫_ℂ).im

/-- The current in real and imaginary coordinates, with the first argument conjugated. -/
theorem current_eq_coordinates (z v : Spinor) :
    current z v = (z false).re * (v false).im - (z false).im * (v false).re +
      (z true).re * (v true).im - (z true).im * (v true).re := by
  simp [current, PiLp.inner_apply, RCLike.inner_apply,
    Complex.add_im, Complex.mul_im]
  ring

/-- The three real Hopf coordinates in the source order `(Z, -Y, X)`. -/
def hopfSpin (z : Spinor) : EuclideanSpace ℝ (Fin 3) :=
  !₂[‖z false‖ ^ 2 - ‖z true‖ ^ 2,
    -2 * (star (z false) * z true).im,
    2 * (star (z false) * z true).re]

/-- The Hopf vector has squared Euclidean norm equal to the fourth power of the spinor norm. -/
theorem hopf_spin_norm_sq (z : Spinor) : ‖hopfSpin z‖ ^ 2 = ‖z‖ ^ 4 := by
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq z,
    EuclideanSpace.real_norm_sq_eq (hopfSpin z)]
  simp [hopfSpin, Fin.sum_univ_succ, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The direction-`e` central derivative with inverse-neighbor boundary convention. -/
def stencil {S : Type*} (e : S ≃ S) (h : ℝ) (ψ : S → Spinor) (x : S) : Spinor :=
  ((1 / (2 * h) : ℝ) : ℂ) • (ψ (e x) - ψ (e.symm x))

/-- For positive spacing, the norm of the central derivative is bounded by `1/h` at every
site of a unit field, with the same bound for every shift permutation. -/
theorem norm_stencil_le_inv {S : Type*} (h : ℝ) (hh : 0 < h) (ψ : UnitSpinorField S)
    (e : S ≃ S) (x : S) : ‖stencil e h ψ.value x‖ ≤ 1 / h := by
  have hp : 0 ≤ 1 / (2 * h) := by positivity
  rw [stencil, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    _ ≤ (1 / (2 * h)) * (‖ψ.value (e x)‖ + ‖ψ.value (e.symm x)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp
    _ = _ := by
      rw [ψ.unit, ψ.unit]
      field_simp
      ring

/-- The residual derivative after subtracting the phase direction selected by the current. -/
def horizontal (z v : Spinor) : Spinor := v - (Complex.I * (current z v : ℂ)) • z

/-- Removing the phase direction subtracts exactly the squared current from the energy. -/
theorem horizontal_norm_sq (z v : Spinor) (hz : ‖z‖ = 1) :
    ‖horizontal z v‖ ^ 2 = ‖v‖ ^ 2 - current z v ^ 2 := by
  have hu := congrArg (fun t : ℝ => t ^ 2) hz
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Complex.sq_norm,
    Complex.normSq_apply, one_pow] at hu ⊢
  have hcurrent : current z v = 1 * ((z false).re * (v false).im -
      (z false).im * (v false).re + (z true).re * (v true).im -
      (z true).im * (v true).re) := by rw [one_mul, current_eq_coordinates]
  have he := Qatlib.Concepts.SpinorSampling.Model.horizontal_identity
    (z false).re (z false).im (z true).re (z true).im
    (v false).re (v false).im (v true).re (v true).im 1 (current z v)
    (by linear_combination hu) hcurrent
  simp [horizontal, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Qatlib.Concepts.SpinorSampling.Model.shiftedEnergy,
    Qatlib.Concepts.SpinorSampling.Model.squaredDerivative, ← pow_two] at he ⊢
  linear_combination he

/-- Projection off the phase direction is contractive in the genuine spinor norm. -/
theorem norm_horizontal_le (z v : Spinor) (hz : ‖z‖ = 1) : ‖horizontal z v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg (horizontal z v)) (norm_nonneg v), horizontal_norm_sq z v hz]
  exact sub_le_self _ (sq_nonneg _)

/-- The magnitude of the current is bounded by the product of the Euclidean norms. -/
theorem abs_current_le (z v : Spinor) : |current z v| ≤ ‖z‖ * ‖v‖ :=
  (Complex.abs_im_le_norm _).trans (norm_inner_le_norm z v)

/-- Subtracting derivative inputs subtracts their currents at a fixed spinor. -/
theorem current_sub (z v w : Spinor) : current z (v - w) = current z v - current z w := by
  simp [current, inner_sub_right]

/-- Subtracting derivative inputs subtracts their projected derivatives at a fixed spinor. -/
theorem horizontal_sub (z v w : Spinor) :
    horizontal z (v - w) = horizontal z v - horizontal z w := by
  rw [horizontal, horizontal, horizontal, current_sub, Complex.ofReal_sub, mul_sub, sub_smul]
  abel

/-- The local physical loss of Equation (5), before division by the squared physical scale. -/
def physicalResidual (κ ε u : ℝ) (z v : Spinor) : ℝ :=
  (κ * current z v - u) ^ 2 +
    ε ^ 2 * ‖(κ : ℂ) • v - (Complex.I * ((κ * current z v : ℝ) : ℂ)) • z‖ ^ 2

/-- The local residual in units where the physical current scale has been divided out. -/
def normalizedResidual (ε t : ℝ) (z v : Spinor) : ℝ :=
  (current z v - t) ^ 2 + ε ^ 2 * ‖horizontal z v‖ ^ 2

/-- Dividing the full physical residual by `κ²` transports the target to `u/κ` and preserves
the regularization weight. No division by the regularization parameter is needed. -/
theorem physical_residual_div_sq (κ ε u : ℝ) (hκ : κ ≠ 0) (z v : Spinor) :
    physicalResidual κ ε u z v / κ ^ 2 = normalizedResidual ε (u / κ) z v := by
  have he : (κ : ℂ) • v - (Complex.I * ((κ * current z v : ℝ) : ℂ)) • z =
      (κ : ℂ) • horizontal z v := by
    rw [horizontal, smul_sub, smul_smul, Complex.ofReal_mul]
    rw [mul_left_comm Complex.I]
  rw [physicalResidual, he, norm_smul, Complex.norm_real, normalizedResidual]
  rw [mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- The difference of two squares is bounded by the difference of the bases times the sum of
their absolute values. -/
private theorem abs_sq_sub_sq_le (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ |a - b| * (|a| + |b|) := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)

/-- A uniform bound on derivative and target magnitudes gives a residual error linear in the
Euclidean derivative error. Both squares, including the covariant regularizer, are retained. -/
theorem normalized_residual_error (ε t B T : ℝ) (z v w : Spinor) (hz : ‖z‖ = 1)
    (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) (ht : |t| ≤ T) :
    |normalizedResidual ε t z v - normalizedResidual ε t z w| ≤
      (2 * (B + T) + ε ^ 2 * (2 * B)) * ‖v - w‖ := by
  have hB : 0 ≤ B := (norm_nonneg v).trans hv
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hv' : |current z v - t| ≤ B + T := by
    have h := abs_current_le z v
    rw [hz, one_mul] at h
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (h.trans hv) ht)
  have hw' : |current z w - t| ≤ B + T := by
    have h := abs_current_le z w
    rw [hz, one_mul] at h
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (h.trans hw) ht)
  have hd : |(current z v - t) - (current z w - t)| ≤ ‖v - w‖ := by
    rw [sub_sub_sub_cancel_right, ← current_sub]
    simpa [hz] using abs_current_le z (v - w)
  have hh : |‖horizontal z v‖ - ‖horizontal z w‖| ≤ ‖v - w‖ := by
    exact (abs_norm_sub_norm_le _ _).trans (by rw [← horizontal_sub]; exact norm_horizontal_le _ _ hz)
  have hb : |‖horizontal z v‖| + |‖horizontal z w‖| ≤ 2 * B := by
    simp only [abs_of_nonneg (norm_nonneg _)]
    linarith [(norm_horizontal_le z v hz).trans hv, (norm_horizontal_le z w hz).trans hw]
  have hvel : |(current z v - t) ^ 2 - (current z w - t) ^ 2| ≤ ‖v - w‖ * (2 * (B + T)) := by
    refine (abs_sq_sub_sq_le _ _).trans (mul_le_mul hd ?_ (by positivity) (norm_nonneg _))
    linarith
  have hreg : |‖horizontal z v‖ ^ 2 - ‖horizontal z w‖ ^ 2| ≤ ‖v - w‖ * (2 * B) :=
    (abs_sq_sub_sq_le _ _).trans (mul_le_mul hh hb (by positivity) (norm_nonneg _))
  rw [normalizedResidual, normalizedResidual,
    show ∀ a b c d : ℝ, a + ε ^ 2 * b - (c + ε ^ 2 * d) = (a - c) + ε ^ 2 * (b - d) by
      intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
  calc
    _ ≤ ‖v - w‖ * (2 * (B + T)) + ε ^ 2 * (‖v - w‖ * (2 * B)) :=
      add_le_add hvel (mul_le_mul_of_nonneg_left hreg (sq_nonneg ε))
    _ = _ := by ring

variable {S J : Type*} [Fintype S] [Fintype J]

/-- Sum over directions and uniform average over sites of the complete normalized residual.
The derivative argument can be a grid stencil or sampled continuous derivative data. -/
def averagedLoss (ψ : UnitSpinorField S) (v : J → S → Spinor) (ε : ℝ)
    (t : J → S → ℝ) : ℝ :=
  (∑ j, ∑ x, normalizedResidual ε (t j x) (ψ.value x) (v j x)) / Fintype.card S

/-- For any finite family of directions, normalizing the entire physical loss is equivalent
to normalizing every target component by the same nonzero scale. -/
theorem averaged_loss_eq_physical (ψ : UnitSpinorField S) (v : J → S → Spinor)
    (κ ε : ℝ) (hκ : κ ≠ 0) (u : J → S → ℝ) :
    averagedLoss ψ v ε (fun j x => u j x / κ) =
      (∑ j, ∑ x, physicalResidual κ ε (u j x) (ψ.value x) (v j x)) /
        (Fintype.card S * κ ^ 2) := by
  simp only [averagedLoss, ← physical_residual_div_sq κ ε _ hκ, ← Finset.sum_div]
  rw [div_div, mul_comm (κ ^ 2)]

variable [Nonempty S]

/-- A site- and direction-uniform derivative error transfers to the difference of the two
complete averaged losses. Applied to the stencil and samples of a continuous derivative,
this bound quantifies the derivative-discretization part of the error. -/
theorem averaged_loss_derivative_error (ψ : UnitSpinorField S) (v w : J → S → Spinor)
    (ε B T δ : ℝ) (t : J → S → ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hv : ∀ j x, ‖v j x‖ ≤ B) (hw : ∀ j x, ‖w j x‖ ≤ B)
    (ht : ∀ j x, |t j x| ≤ T) (hd : ∀ j x, ‖v j x - w j x‖ ≤ δ) :
    |averagedLoss ψ v ε t - averagedLoss ψ w ε t| ≤
      (Fintype.card J : ℝ) * (2 * (B + T) + ε ^ 2 * (2 * B)) * δ := by
  let C := 2 * (B + T) + ε ^ 2 * (2 * B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [averagedLoss, averagedLoss, ← sub_div, abs_div, abs_of_pos hM, div_le_iff₀ hM,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : J, ∑ _ : S, C * δ := by
      refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun x _ =>
        (normalized_residual_error ε (t j x) B T (ψ.value x) (v j x) (w j x)
          (ψ.unit x) (hv j x) (hw j x) (ht j x)).trans (mul_le_mul_of_nonneg_left (hd j x) hC)
    _ = _ := by simp [nsmul_eq_mul, C]; ring

end
end Qatlib.Concepts.SpinorSampling.Model
