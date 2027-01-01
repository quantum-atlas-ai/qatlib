/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralPoint

@[expose] public section

/-!
# Comparing spectral projections at two times

All identities are exact on the original Hilbert space. The projections
select the complete eigenspaces in [ElgartHagedorn2012SwitchAdiab,
Assumption I.1]. No bound on their ranks enters the estimates.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Isolated

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {H K : (E →L[ℂ] E)} {e f g : ℝ}

/-- The image of the isolated projection has energy e. -/
theorem mul_proj (h : Isolated H e g) : H * proj H e = e • proj H e := by
  have he := h.shift_proj
  rwa [shifted, sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at he

/-- The projection extracts the component of H with energy e from either side. -/
theorem proj_mul (h : Isolated H e g) : proj H e * H = e • proj H e := by
  have he := h.proj_shift
  rwa [shifted, mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at he

/-- The regularized operator H − e + P is invertible with inverse R + P,
where R is the reduced inverse. -/
def regularized (h : Isolated H e g) : (E →L[ℂ] E)ˣ where
  val := shifted H e + proj H e
  inv := reduced H e + proj H e
  val_inv := by
    rw [add_mul, mul_add, mul_add, h.shift_reduced, h.shift_proj, h.proj_reduced,
      h.idempotent, add_zero, zero_add, sub_add_cancel]
  inv_val := by
    rw [add_mul, mul_add, mul_add, h.reduced_shift, h.reduced_proj, h.proj_shift,
      h.idempotent, add_zero, zero_add, sub_add_cancel]

/-- The reduced inverse can be recovered by ordinary Banach algebra inversion
after adding the spectral projection to the shifted operator. -/
theorem reduced_eq (h : Isolated H e g) :
    reduced H e = Ring.inverse (shifted H e + proj H e) - proj H e := by
  have ht : Ring.inverse (shifted H e + proj H e) = reduced H e + proj H e :=
    Ring.inverse_unit h.regularized
  rw [ht, add_sub_cancel_right]

/-- A vector is fixed by the spectral projection exactly when it satisfies
the eigenvalue equation, including in a degenerate eigenspace. -/
theorem fixes_iff (h : Isolated H e g) (v : E) :
    proj H e v = v ↔ H v = e • v := by
  constructor
  · intro hv
    have ha := DFunLike.congr_fun h.mul_proj v
    rwa [mul_apply_eq_comp, smul_apply, hv] at ha
  · intro hv
    have ha := DFunLike.congr_fun h.reduced_shift v
    simp only [mul_apply_eq_comp, shifted, sub_apply,
      smul_apply, one_apply_eq_self, hv, sub_self, map_zero] at ha
    exact (sub_eq_zero.mp ha.symm).symm

/-- The projected range is precisely the set of energy-e eigenvectors with zero included. -/
theorem range_proj (h : Isolated H e g) :
    Set.range (proj H e) = {v : E | H v = e • v} := by
  ext v
  rw [Set.mem_ofPred, ← h.fixes_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact DFunLike.congr_fun h.idempotent x
  · exact fun hv => ⟨v, hv⟩

/-- The certified gap controls the norm of the vector outside the eigenspace
by the residual of its eigenvalue equation. -/
theorem gap_action (h : Isolated H e g) (v : E) :
    g * ‖v - proj H e v‖ ≤ ‖shifted H e v‖ := by
  have he : reduced H e (shifted H e v) = v - proj H e v :=
    DFunLike.congr_fun h.reduced_shift v
  have ht := ((reduced H e).le_opNorm (shifted H e v)).trans
    (mul_le_mul_of_nonneg_right h.reduced_le (norm_nonneg _))
  rw [he, ← div_eq_inv_mul, le_div_iff₀ h.positive, mul_comm] at ht
  exact ht

/-- Two distinct times obey an exact finite-difference formula for the projections.
The two reduced inverses remove the complementary blocks. -/
theorem difference (h : Isolated H e g) (h' : Isolated K f g) :
    proj K f - proj H e =
      -(reduced H e * (shifted K f - shifted H e) * proj K f) -
      proj H e * (shifted K f - shifted H e) * reduced K f := by
  rw [mul_sub, sub_mul, mul_assoc (reduced H e) (shifted K f), h'.shift_proj,
    h.reduced_shift, mul_sub, h.proj_shift, sub_zero, mul_assoc (proj H e) (shifted K f),
    h'.shift_reduced]
  noncomm_ring

/-- The projection difference is bounded by twice the norm of the difference of
the shifted Hamiltonians divided by their common lower gap bound. -/
theorem difference_le (h : Isolated H e g) (h' : Isolated K f g) :
    ‖proj K f - proj H e‖ ≤ 2 * g⁻¹ * ‖shifted K f - shifted H e‖ := by
  rw [h.difference h']
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  let D := shifted K f - shifted H e
  have ht (A B : (E →L[ℂ] E)) : ‖A * D * B‖ ≤ ‖A‖ * ‖D‖ * ‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  refine le_trans (add_le_add (ht _ _) (ht _ _)) ?_
  rw [h.proj_norm, h'.proj_norm, mul_one, one_mul]
  change _ ≤ 2 * g⁻¹ * ‖D‖
  linarith [mul_le_mul_of_nonneg_right h.reduced_le (norm_nonneg D),
    mul_le_mul_of_nonneg_left h'.reduced_le (norm_nonneg D)]

/-- The overlap of two spectral subspaces converts the operator difference into
a scalar energy difference. This permits differentiation with no assumed energy derivative. -/
theorem energy_difference (h : Isolated H e g) (h' : Isolated K f g) :
    proj H e * (K - H) * proj K f = (f - e) • (proj H e * proj K f) := by
  rw [mul_sub, sub_mul, mul_assoc, h'.mul_proj, h.proj_mul, mul_smul_comm, smul_mul_assoc,
    sub_smul]

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Isolated
