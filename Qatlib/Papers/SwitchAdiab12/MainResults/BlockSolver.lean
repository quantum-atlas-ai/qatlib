/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralComparison
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Solving the two equations at one order

For a derivative Y and the lower-order convolution S, (II.2) of
[ElgartHagedorn2012SwitchAdiab] prescribes both X − PX − XP and
the commutator of H with X. The solution splits into diagonal and
off-diagonal parts. These formulas do not require a choice of eigenbasis.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The diagonal correction from S and the off-diagonal solution for source Y
at one isolated energy. The hierarchy supplies Y equal to i times the previous derivative. -/
def correction {B : Type*} [Ring B] (P R S Y : B) : B :=
  (1 - (P + P)) * S + (R * Y * P - P * Y * R)

section Algebra

variable {B : Type*} [Ring B] {D P R : B}

private theorem diagonal_part (hP : P * P = P) (X : B) :
    (1 - (P + P)) * (X - P * X - X * P) = X - P * X - X * P + (P * X * P + P * X * P) := by
  rw [sub_mul, one_mul, add_mul, mul_sub P, mul_sub P, ← mul_assoc P P, hP]
  noncomm_ring

private theorem off_diagonal_part (hDP : D * P = 0) (hPD : P * D = 0)
    (hDR : D * R = 1 - P) (hRD : R * D = 1 - P) (X : B) :
    R * (D * X - X * D) * P - P * (D * X - X * D) * R =
      (1 - P) * X * P + P * X * (1 - P) := by
  rw [mul_sub, sub_mul, ← mul_assoc R D, hRD, mul_assoc R (X * D),
    mul_assoc X D, hDP, mul_zero, mul_zero, sub_zero,
    mul_sub, sub_mul _ _ R, ← mul_assoc P D, hPD, zero_mul, zero_mul,
    mul_assoc P (X * D), mul_assoc X D, hDR, ← mul_assoc P X]
  abel

private theorem recover {P D R : B} (hP : P * P = P) (hDP : D * P = 0)
    (hPD : P * D = 0) (hDR : D * R = 1 - P) (hRD : R * D = 1 - P) (X : B) :
    correction P R (X - P * X - X * P) (D * X - X * D) = X := by
  rw [correction, diagonal_part hP, off_diagonal_part hDP hPD hDR hRD]
  noncomm_ring

private theorem projection_equation (hP : P * P = P) (hRP : R * P = 0)
    (hPR : P * R = 0) (S Y : B) (hS : S * P = P * S) :
    correction P R S Y - P * correction P R S Y - correction P R S Y * P = S := by
  have hs : P * ((1 - (P + P)) * S) = -(P * S) := by
    rw [← mul_assoc, mul_sub, mul_one, mul_add, hP]
    noncomm_ring
  have ht : (1 - (P + P)) * S * P = -(P * S) := by
    rw [mul_assoc, hS, ← mul_assoc, sub_mul, one_mul, add_mul, hP]
    noncomm_ring
  have hl : P * (R * Y * P - P * Y * R) = -(P * Y * R) := by
    rw [mul_sub, ← mul_assoc P, ← mul_assoc P, hPR, zero_mul, zero_mul,
      ← mul_assoc P, ← mul_assoc P, hP, zero_sub]
  have hr : (R * Y * P - P * Y * R) * P = R * Y * P := by
    rw [sub_mul, mul_assoc (R * Y), hP, mul_assoc (P * Y), hRP, mul_zero, sub_zero]
  rw [correction, mul_add P, hs, hl, add_mul _ _ P, ht, hr]
  noncomm_ring

private theorem comm_equation (hP : P * P = P) (hDP : D * P = 0)
    (hPD : P * D = 0) (hDR : D * R = 1 - P) (hRD : R * D = 1 - P)
    (S Y : B) (hS : D * S - S * D = Y - P * Y - Y * P) :
    D * correction P R S Y - correction P R S Y * D = Y := by
  have hcomm : D * (1 - (P + P)) = (1 - (P + P)) * D := by
    rw [mul_sub, mul_one, mul_add, hDP, sub_mul, one_mul, add_mul, hPD]
  have ha : D * ((1 - (P + P)) * S) - (1 - (P + P)) * S * D =
      (1 - (P + P)) * (Y - P * Y - Y * P) := by
    rw [← mul_assoc, hcomm, mul_assoc, mul_assoc, ← mul_sub, hS]
  have hb : D * (R * Y * P - P * Y * R) - (R * Y * P - P * Y * R) * D =
      (1 - P) * Y * P + P * Y * (1 - P) := by
    rw [mul_sub, ← mul_assoc D, ← mul_assoc D, hDR,
      ← mul_assoc D, ← mul_assoc D, hDP, zero_mul, zero_mul,
      sub_mul _ _ D, mul_assoc (R * Y), hPD, mul_zero, mul_assoc (P * Y), hRD]
    abel
  rw [correction, mul_add D, add_mul _ _ D, add_sub_add_comm, ha, hb, diagonal_part hP]
  noncomm_ring

end Algebra

namespace Isolated

variable {H : (E →L[ℂ] E)} {e g : ℝ}

omit [CompleteSpace E] in
private theorem shifted_commutator (X : (E →L[ℂ] E)) :
    shifted H e * X - X * shifted H e = H * X - X * H := by
  rw [shifted, sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_one]
  abel

/-- The two pieces of the hierarchy determine X uniquely by the reduced inverse. -/
theorem recover_operator (h : Isolated H e g) (X : (E →L[ℂ] E)) :
    correction (proj H e) (reduced H e) (X - proj H e * X - X * proj H e)
      (H * X - X * H) = X := by
  rw [← shifted_commutator (e := e)]
  exact recover h.idempotent h.shift_proj h.proj_shift h.shift_reduced h.reduced_shift X

/-- When S commutes with the projection and its Hamiltonian commutator is the
diagonal defect of Y, the correction solves both operator equations exactly. -/
theorem solve (h : Isolated H e g) (S Y : (E →L[ℂ] E)) (hs : S * proj H e = proj H e * S)
    (hc : H * S - S * H = Y - proj H e * Y - Y * proj H e) :
    let X := correction (proj H e) (reduced H e) S Y
    X - proj H e * X - X * proj H e = S ∧ H * X - X * H = Y := by
  refine ⟨projection_equation h.idempotent h.reduced_proj h.proj_reduced S Y hs, ?_⟩
  rw [← shifted_commutator (e := e)]
  exact comm_equation h.idempotent h.shift_proj h.proj_shift h.shift_reduced h.reduced_shift
    S Y ((shifted_commutator S).trans hc)

end Isolated

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
