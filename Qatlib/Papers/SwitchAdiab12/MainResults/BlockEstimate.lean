/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.BlockSolver

@[expose] public section

/-!
# A gap estimate without a rank factor

In the inverse commutator for [ElgartHagedorn2012SwitchAdiab, (II.2a)]
the two off-diagonal blocks together cost one reciprocal gap. Conjugating
a projection commutator by the contraction P + gR gives this constant.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Isolated

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {H : (E →L[ℂ] E)} {e g : ℝ}

private theorem double_commutator {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (P Y : B) (hP : ‖(1 : B) - (P + P)‖ ≤ 1) :
    ‖Y * P - P * Y‖ ≤ ‖Y‖ := by
  let J := (1 : B) - (P + P)
  have he : (2 : ℝ) • (Y * P - P * Y) = J * Y - Y * J := by
    rw [two_smul ℝ]
    unfold J
    noncomm_ring
  have ht := calc
    ‖(2 : ℝ) • (Y * P - P * Y)‖ = ‖J * Y - Y * J‖ := by rw [he]
    _ ≤ ‖J * Y‖ + ‖Y * J‖ := norm_sub_le _ _
    _ ≤ ‖J‖ * ‖Y‖ + ‖Y‖ * ‖J‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1 * ‖Y‖ + ‖Y‖ * 1 := add_le_add
        (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
  linarith

private theorem scaled_blocks {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (P R Y : B) (c : ℝ) (hid : P * P = P) (hpr : P * R = 0) (hrp : R * P = 0) :
    (P + c • R) * (Y * P - P * Y) * (P + c • R) =
      c • (R * Y * P - P * Y * R) := by
  have hl : P * (P + c • R) = P := by rw [mul_add, hid, mul_smul_comm, hpr, smul_zero, add_zero]
  have hr : (P + c • R) * P = P := by rw [add_mul, hid, smul_mul_assoc, hrp, smul_zero, add_zero]
  rw [mul_sub, sub_mul, ← mul_assoc _ P Y, hr, mul_assoc _ _ (P + c • R),
    mul_assoc Y P, hl, ← mul_assoc, add_mul, add_mul, mul_add,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

/-- The inverse commutator on the two off-diagonal blocks costs at most one
inverse gap in operator norm, independently of spectral multiplicity. -/
theorem off_diagonal_le (h : Isolated H e g) (Y : (E →L[ℂ] E)) :
    ‖reduced H e * Y * proj H e - proj H e * Y * reduced H e‖ ≤ g⁻¹ * ‖Y‖ := by
  let M := proj H e + g • reduced H e
  let Z := Y * proj H e - proj H e * Y
  have hm : ‖M‖ ≤ 1 := h.combined_le
  have hz : ‖Z‖ ≤ ‖Y‖ := double_commutator _ _ (by
    simpa only [two_smul ℝ] using h.reflection_le)
  rw [← div_eq_inv_mul, le_div_iff₀ h.positive, mul_comm,
    ← Real.norm_of_nonneg h.positive.le, ← norm_smul,
    ← scaled_blocks (proj H e) (reduced H e) Y g h.idempotent h.proj_reduced h.reduced_proj]
  exact calc
    ‖M * Z * M‖ ≤ ‖M * Z‖ * ‖M‖ := norm_mul_le _ _
    _ ≤ ‖M * Z‖ := mul_le_of_le_one_right (norm_nonneg _) hm
    _ ≤ ‖M‖ * ‖Z‖ := norm_mul_le _ _
    _ ≤ ‖Z‖ := mul_le_of_le_one_left (norm_nonneg _) hm
    _ ≤ ‖Y‖ := hz

/-- A bound on X follows from its linearized projection defect and its
Hamiltonian commutator. Only the commutator term incurs an inverse gap. -/
theorem split_estimate (h : Isolated H e g) (X : (E →L[ℂ] E)) :
    ‖X‖ ≤ ‖X - proj H e * X - X * proj H e‖ + g⁻¹ * ‖H * X - X * H‖ := by
  conv_lhs => rw [← h.recover_operator X]
  unfold correction
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.off_diagonal_le _))
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (by simpa only [two_smul ℝ] using h.reflection_le))

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Isolated
