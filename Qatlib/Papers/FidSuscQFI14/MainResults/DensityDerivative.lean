/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Density derivatives and square-root weights

Equation (12) of the [first arXiv version](https://arxiv.org/pdf/1401.3154v1)
places square-root weights in the unsandwiched derivative. The diagonal
rank-two example checks the derivative of an actual density-matrix path.
-/

namespace Qatlib.Papers.FidSuscQFI14.MainResults

open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

set_option autoImplicit false
set_option warningAsError true

/-- The matrix space for a state of support dimension two in an ambient qutrit. -/
abbrev QutritMatrix := Matrix (Fin 3) (Fin 3) ℂ

/-- The diagonal eigenvalues of the fixed-basis example. -/
noncomputable def varyingWeights (θ : ℝ) : Fin 3 → ℝ :=
  ![1 / 2 + θ, 1 / 2 - θ, 0]

/-- The true density-matrix path when the two varying weights are positive. -/
noncomputable def varyingDensity (θ : ℝ) : QutritMatrix :=
  Matrix.diagonal fun i => (varyingWeights θ i : ℂ)

/-- The two positive weights of the diagonal example give rank two. -/
theorem varying_density_rank {θ : ℝ} (hθl : -(1 / 2 : ℝ) < θ) (hθr : θ < 1 / 2) :
    (varyingDensity θ).rank = 2 := by
  classical
  rw [varyingDensity, Matrix.rank_diagonal]
  let e : {i : Fin 3 // (varyingWeights θ i : ℂ) ≠ 0} ≃ {i : Fin 3 // i ≠ 2} :=
    Equiv.subtypeEquivRight fun i => by
      fin_cases i
      · have hp : 0 < 1 / 2 + θ := by linarith
        change ((↑(1 / 2 + θ) : ℂ) ≠ 0) ↔ (0 : Fin 3) ≠ 2
        rw [Complex.ofReal_ne_zero]
        exact iff_of_true hp.ne' (by decide)
      · have hp : 0 < 1 / 2 - θ := by linarith
        change ((↑(1 / 2 - θ) : ℂ) ≠ 0) ↔ (1 : Fin 3) ≠ 2
        rw [Complex.ofReal_ne_zero]
        exact iff_of_true hp.ne' (by decide)
      · simp [varyingWeights]
  rw [Fintype.card_congr e]
  decide

/-- The diagonal path consists of trace-one positive matrices in an open neighborhood. -/
theorem varying_density_physical {θ : ℝ} (hθl : -(1 / 2 : ℝ) < θ) (hθr : θ < 1 / 2) :
    (varyingDensity θ).PosSemidef ∧ (varyingDensity θ).trace = 1 ∧
      (varyingDensity θ).rank = 2 := by
  refine ⟨?_, ?_, varying_density_rank hθl hθr⟩
  · apply Matrix.PosSemidef.diagonal
    intro i
    apply (RCLike.ofReal_nonneg (K := ℂ)).2
    fin_cases i
    · change (0 : ℝ) ≤ 1 / 2 + θ
      linarith
    · change (0 : ℝ) ≤ 1 / 2 - θ
      linarith
    · exact le_rfl
  · rw [varyingDensity, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp [varyingWeights]
    ring

/-- The derivative matrix of the varying eigenvalues in their fixed basis. -/
def varyingTangent : QutritMatrix := Matrix.diagonal ![1, -1, 0]

/-- The actual matrix derivative along the diagonal density path. -/
theorem varying_density_hasDerivAt (θ : ℝ) :
    HasDerivAt varyingDensity varyingTangent θ := by
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := by
    simpa using HasDerivAt.ofReal_comp (hasDerivAt_id θ)
  have hminus := HasDerivAt.const_sub (2⁻¹ : ℂ) hcast
  change HasDerivAt (fun t => fun i j : Fin 3 => varyingDensity t i j)
    (fun i j : Fin 3 => varyingTangent i j) θ
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [varyingDensity, varyingWeights, varyingTangent] <;>
    first | exact hcast | exact hminus | exact hasDerivAt_const θ (_ : ℂ)

/-- The expression printed on the right of Eq. (12), using arbitrary overlap data. -/
noncomputable def printedDerivativeEntry (weights slopes : Fin 3 → ℝ) (overlap : QutritMatrix)
    (i j : Fin 3) : ℂ :=
  ((weights i * slopes i : ℝ) : ℂ) * (if i = j then 1 else 0) +
    ((Real.sqrt (weights i * weights j) * (weights i - weights j) : ℝ) : ℂ) * overlap i j

/-- The true derivative of the first diagonal entry is one at the base point. -/
theorem varying_density_deriv_zero_zero :
    deriv (fun θ => varyingDensity θ 0 0) 0 = (1 : ℂ) := by
  have h : HasDerivAt (fun θ => varyingDensity θ 0 0) (varyingTangent 0 0) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (varying_density_hasDerivAt 0) 0) 0
  rw [h.deriv]
  simp [varyingTangent]

/-- At that same point the printed expression gives one half, so Eq. (12) fails. -/
theorem printed_derivative_counterexample (overlap : QutritMatrix) :
    printedDerivativeEntry (varyingWeights 0) ![1, -1, 0] overlap 0 0 = (1 / 2 : ℂ) ∧
    deriv (fun θ => varyingDensity θ 0 0) 0 ≠
      printedDerivativeEntry (varyingWeights 0) ![1, -1, 0] overlap 0 0 := by
  have hp : printedDerivativeEntry (varyingWeights 0) ![1, -1, 0] overlap 0 0 = (1 / 2 : ℂ) := by
    norm_num [printedDerivativeEntry, varyingWeights]
  refine ⟨hp, ?_⟩
  rw [varying_density_deriv_zero_zero, hp]
  norm_num

end Qatlib.Papers.FidSuscQFI14.MainResults


/-!
# A moving support at fixed rank

The density path conjugates a rank-two qutrit state by a rotation in the
plane spanned by basis vectors zero and two. Its derivative has an entry
between the original support and kernel. Sandwiching by the base state's
positive square root removes the entries involving its kernel.
-/

namespace Qatlib.Papers.FidSuscQFI14.MainResults

open Matrix
open scoped ComplexOrder

section Differentiation

open scoped Matrix.Norms.Elementwise

set_option autoImplicit false
set_option warningAsError true

/-- A rotation of the first and third basis vectors, fixing the middle vector. -/
noncomputable def supportRotation (θ : ℝ) : QutritMatrix :=
  !![(Real.cos θ : ℂ), 0, -(Real.sin θ : ℂ);
     0, 1, 0;
     (Real.sin θ : ℂ), 0, (Real.cos θ : ℂ)]

/-- Cosine of a real input is fixed by complex conjugation. -/
private theorem star_cos_of_real (θ : ℝ) :
    (starRingEnd ℂ) (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
  simp only [← Complex.ofReal_cos, Complex.conj_ofReal]

/-- Sine of a real input is fixed by complex conjugation. -/
private theorem star_sin_of_real (θ : ℝ) :
    (starRingEnd ℂ) (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
  simp only [← Complex.ofReal_sin, Complex.conj_ofReal]

/-- The rotation columns are orthonormal. -/
theorem support_rotation_adjoint_mul (θ : ℝ) :
    (supportRotation θ)ᴴ * supportRotation θ = 1 := by
  have h : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [supportRotation, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      star_cos_of_real, star_sin_of_real] <;>
    first | simpa only [pow_two] using h | simpa only [pow_two, add_comm] using h | ring

/-- A unitary conjugation fixing the two eigenvalues and rotating their support. -/
noncomputable def rotatingDensity (θ : ℝ) : QutritMatrix :=
  supportRotation θ * varyingDensity 0 * (supportRotation θ)ᴴ

/-- The moving-support family is a rank-two density matrix at every parameter. -/
theorem rotating_density_physical (θ : ℝ) :
    (rotatingDensity θ).PosSemidef ∧ (rotatingDensity θ).trace = 1 ∧
      (rotatingDensity θ).rank = 2 := by
  have hρ := varying_density_physical (θ := 0) (by norm_num) (by norm_num)
  have hu := Matrix.isUnit_det_of_left_inverse (support_rotation_adjoint_mul θ)
  have hv := Matrix.isUnit_det_of_right_inverse (support_rotation_adjoint_mul θ)
  refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_, ?_⟩
  · unfold rotatingDensity
    rw [Matrix.trace_mul_cycle, support_rotation_adjoint_mul, one_mul, hρ.2.1]
  · unfold rotatingDensity
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hv,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu,
      hρ.2.2]

/-- Entry expansion of the conjugated density matrix. -/
theorem rotating_density_entries (θ : ℝ) :
    rotatingDensity θ =
      !![((Real.cos θ * Real.cos θ / 2 : ℝ) : ℂ), 0,
          ((Real.cos θ * Real.sin θ / 2 : ℝ) : ℂ);
         0, 1 / 2, 0;
         ((Real.sin θ * Real.cos θ / 2 : ℝ) : ℂ), 0,
          ((Real.sin θ * Real.sin θ / 2 : ℝ) : ℂ)] := by
  ext i j
  unfold rotatingDensity varyingDensity
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [varyingWeights, supportRotation, star_cos_of_real, star_sin_of_real] <;> ring

/-- The rotating and varying families share the same base state. -/
theorem rotating_density_zero : rotatingDensity 0 = varyingDensity 0 := by
  rw [rotating_density_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [varyingDensity, varyingWeights]

/-- The actual tangent of the rotating density at zero. -/
noncomputable def rotatingTangent : QutritMatrix :=
  !![0, 0, 1 / 2; 0, 0, 0; 1 / 2, 0, 0]

/-- Differentiating the full complex matrix path along a real parameter gives the tangent. -/
theorem rotating_density_hasDerivAt : HasDerivAt rotatingDensity rotatingTangent 0 := by
  have hc : HasDerivAt (fun t : ℝ => Complex.cos (t : ℂ)) 0 0 := by
    simpa using HasDerivAt.ofReal_comp (Real.hasDerivAt_cos 0)
  have hs : HasDerivAt (fun t : ℝ => Complex.sin (t : ℂ)) 1 0 := by
    simpa using HasDerivAt.ofReal_comp (Real.hasDerivAt_sin 0)
  have hcc : HasDerivAt (fun t : ℝ => Complex.cos ↑t * Complex.cos ↑t / 2) 0 0 := by
    simpa using HasDerivAt.div_const (hc.mul hc) (2 : ℂ)
  have hcs : HasDerivAt (fun t : ℝ => Complex.cos ↑t * Complex.sin ↑t / 2) (2⁻¹) 0 := by
    simpa [one_div] using HasDerivAt.div_const (hc.mul hs) (2 : ℂ)
  have hsc : HasDerivAt (fun t : ℝ => Complex.sin ↑t * Complex.cos ↑t / 2) (2⁻¹) 0 := by
    simpa [one_div] using HasDerivAt.div_const (hs.mul hc) (2 : ℂ)
  have hss : HasDerivAt (fun t : ℝ => Complex.sin ↑t * Complex.sin ↑t / 2) 0 0 := by
    simpa using HasDerivAt.div_const (hs.mul hs) (2 : ℂ)
  change HasDerivAt (fun t => fun i j : Fin 3 => rotatingDensity t i j)
    (fun i j : Fin 3 => rotatingTangent i j) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [rotating_density_entries, rotatingTangent] <;>
    first | exact hcc | exact hcs | exact hsc | exact hss | exact hasDerivAt_const (0 : ℝ) (_ : ℂ)

/-- The derivative connects the base support to its kernel, whose basis index is two. -/
theorem rotating_derivative_crosses_support :
    (∀ i, rotatingDensity 0 i 2 = 0) ∧ rotatingDensity 0 0 0 = (1 / 2 : ℂ) ∧
      deriv (fun θ => rotatingDensity θ 0 2) 0 = (1 / 2 : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [rotating_density_zero, varyingDensity, varyingWeights]
  · simp [rotating_density_zero, varyingDensity, varyingWeights]
  · have h : HasDerivAt (fun θ => rotatingDensity θ 0 2) (rotatingTangent 0 2) 0 :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp rotating_density_hasDerivAt 0) 2
    rw [h.deriv]
    simp [rotatingTangent]

end Differentiation

/-- The symmetric logarithmic derivative on the rotating support has a fixed mixed entry. -/
theorem rotating_sld_support_entry (L : QutritMatrix)
    (hL : rotatingTangent =
      (1 / 2 : ℂ) • (rotatingDensity 0 * L + L * rotatingDensity 0)) :
    L 0 2 = 2 := by
  have entry := congrArg (fun M : QutritMatrix => M 0 2) hL
  have equation : (1 / 2 : ℂ) = (1 / 2 : ℂ) * ((1 / 2 : ℂ) * L 0 2) := by
    simpa [rotatingTangent, rotating_density_zero, varyingDensity, varyingWeights,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] using entry
  calc
    L 0 2 = 4 * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * L 0 2)) := by ring
    _ = 4 * (1 / 2 : ℂ) := by rw [← equation]
    _ = 2 := by norm_num

/-- The rotating tangent admits an actual Hermitian symmetric logarithmic derivative. -/
theorem rotating_sld_exists :
    ∃ L : QutritMatrix, L.IsHermitian ∧
      rotatingTangent = (1 / 2 : ℂ) • (rotatingDensity 0 * L + L * rotatingDensity 0) := by
  let L : QutritMatrix := !![0, 0, 2; 0, 0, 0; 2, 0, 0]
  refine ⟨L, ?_, ?_⟩
  · change Lᴴ = L
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.conjTranspose_apply]
  · rw [rotating_density_zero, varyingDensity]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [L, rotatingTangent, varyingWeights]

section SquareRoot

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The positive matrix square root of the rank-two base state, computed in its fixed basis. -/
theorem base_density_sqrt :
    CFC.sqrt (varyingDensity 0) =
      Matrix.diagonal (fun i => (Real.sqrt (varyingWeights 0 i) : ℂ)) := by
  apply CFC.sqrt_unique
  · rw [Matrix.diagonal_mul_diagonal, varyingDensity]
    congr 1
    funext i
    have h : 0 ≤ varyingWeights 0 i := by
      fin_cases i
      · change (0 : ℝ) ≤ 1 / 2 + 0
        norm_num
      · change (0 : ℝ) ≤ 1 / 2 - 0
        norm_num
      · exact le_rfl
    exact_mod_cast (Real.mul_self_sqrt h)
  · apply Matrix.PosSemidef.nonneg
    exact Matrix.PosSemidef.diagonal fun i => (RCLike.ofReal_nonneg (K := ℂ)).2 (Real.sqrt_nonneg _)

/-- The entry from Eq. (12) is the weighted entry of the true square-root sandwich in this example. -/
theorem weighted_diagonal_entry :
    (CFC.sqrt (varyingDensity 0) * varyingTangent * CFC.sqrt (varyingDensity 0)) 0 0 =
    (1 / 2 : ℂ) := by
  rw [base_density_sqrt, varyingTangent, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have h0 : varyingWeights 0 0 = (1 / 2 : ℝ) := by simp [varyingWeights]
  rw [Matrix.diagonal_apply_eq, h0]
  change ((Real.sqrt (1 / 2 : ℝ) : ℂ) * 1) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = 1 / 2
  rw [mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Both matrix factors in the square-root sandwich remove entries involving the base kernel. -/
theorem sqrt_sandwich_supported (B : QutritMatrix) (i j : Fin 3) (h : i = 2 ∨ j = 2) :
    (CFC.sqrt (rotatingDensity 0) * B * CFC.sqrt (rotatingDensity 0)) i j = 0 := by
  rw [rotating_density_zero, base_density_sqrt, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases h with rfl | rfl <;> simp [varyingWeights]

end SquareRoot
end Qatlib.Papers.FidSuscQFI14.MainResults
