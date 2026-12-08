/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLegalGap

@[expose] public section

/-!
# The legal ground states of the two geometrical endpoints

The first legal ground state is the initial gamma vector.
The final ground state in [AharonovEtAl2007Adiabatic],
Lemma 4.6, is the normalized sum of the zero-input history
vectors over the actual geometrical clock.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexOrder
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.SpectralGap
  (HS0_zero S0Init_eq_diagonal S0Init_isPositive)

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The normalized constant coordinate vector on the reduced clock. -/
def geometryUniformClock (L : ℕ) : Vector (Fin (L + 1)) :=
  fun _ => (↑((Real.sqrt ((L : ℝ) + 1))⁻¹) : ℂ)

/-- The constant vector has unit norm over the complete clock. -/
theorem geometry_uniform_normalized (L : ℕ) : IsNormalized (geometryUniformClock L) := by
  have hN : 0 < (L : ℝ) + 1 := by positivity
  simp only [IsNormalized, normSq, geometryUniformClock, Complex.normSq_ofReal, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [← pow_two, inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']

/-- The constant vector is a zero-energy ground vector of the final reduced clock. -/
theorem geometry_uniform_clock_ground (L : ℕ) (hL : 1 ≤ L) :
    IsGroundVector (HS0 L 1) (geometryUniformClock L) := by
  have hH : (HS0 L 1).mat = S0Final L := by
    change ((↑((1 : ℝ) - 1) : ℂ) • S0Init L) + ((1 : ℝ) : ℂ) • S0Final L = _
    simp
  have hDiff : clockDiff L *ᵥ geometryUniformClock L = 0 := by
    ext l
    simp [Matrix.mulVec, dotProduct, clockDiff, sub_mul, Finset.sum_sub_distrib, ite_mul,
      geometryUniformClock]
  have hZero : (HS0 L 1).mat *ᵥ geometryUniformClock L = 0 := by
    rw [hH, final_eq_gram L hL, smul_mulVec, ← mulVec_mulVec, hDiff, mulVec_zero, smul_zero]
  refine ⟨geometry_uniform_normalized L, fun w _ => ?_⟩
  rw [show rayleigh (HS0 L 1).mat (geometryUniformClock L) = 0 by
      rw [rayleigh, hZero, dotProduct_zero, Complex.zero_re],
    hH, final_eq_gram L hL, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, rayleigh_real_smul]
  exact mul_nonneg (by norm_num) ((posSemidef_conjTranspose_mul_self (clockDiff L)).re_dotProduct_nonneg w)

/-- The zero clock coordinate is a ground vector of the initial reduced clock. -/
theorem geometry_first_clock_ground (L : ℕ) :
    IsGroundVector (HS0 L 0) (basisKet (0 : Fin (L + 1))) := by
  have hket : basisKet (0 : Fin (L + 1)) = Pi.single 0 (1 : ℂ) := by
    ext j
    by_cases h : j = 0 <;> simp [basisKet, h]
  have hZero : (HS0 L 0).mat *ᵥ basisKet (0 : Fin (L + 1)) = 0 := by
    rw [HS0_zero, S0Init_eq_diagonal, hket, diagonal_mulVec_single]
    simp
  refine ⟨normSq_basisKet _, fun w _ => ?_⟩
  rw [show rayleigh (HS0 L 0).mat (basisKet (0 : Fin (L + 1))) = 0 by
      rw [rayleigh, hZero, dotProduct_zero, Complex.zero_re], HS0_zero]
  exact S0Init_isPositive L w

/-- The zero-input lift of any ground clock vector is a ground vector of the legal physical path. -/
theorem geometry_zero_lift_ground {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (v : Vector (Fin (clockLength n R + 1))) (hv : IsGroundVector (HS0 (clockLength n R) s) v) :
    IsGroundVector (geometryLegalPath h C s) (zeroInputLift v) := by
  have hE := (geometry_legal_energy_gap h hL C s hs hs').1
  refine ⟨(zero_input_lift_norm v).trans hv.1, fun w hw => ?_⟩
  rw [zero_input_lift_rayleigh h hL C, rayleigh_of_groundVector _ (by simp) v hv, ← hE]
  exact groundEnergy_le_rayleigh _ _ w hw

/-- Applying the physical gamma embedding to a zero-input lift sums physical history slices. -/
theorem geometry_zero_lift_embed {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (v : Vector (Fin (clockLength n R + 1))) (w : Basis n R) :
    (gammaEmbed hn C *ᵥ zeroInputLift v) w =
      ∑ t : Fin (clockLength n R + 1), geometryGamma hn C t (fun _ => 0) w * v t := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
  · simp [gammaEmbed, zeroInputLift]
  · intro x _ hx
    simp [zeroInputLift, hx]
  · simp

/-- The geometrical normalized history vector in the full lattice basis. -/
def geometryHistory {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) : Vector (Basis n R) :=
  ((Real.sqrt ((clockLength n R : ℝ) + 1))⁻¹ : ℝ) •
    (∑ t : Fin (clockLength n R + 1), geometryGamma hn C t (fun _ => 0))

/-- The zero-input constant clock represents precisely the paper's physical history vector. -/
theorem geometry_history_from_clock {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) :
    gammaEmbed hn C *ᵥ zeroInputLift (geometryUniformClock (clockLength n R)) = geometryHistory hn C := by
  funext w
  rw [geometry_zero_lift_embed]
  simp only [geometryHistory, geometryUniformClock, Pi.smul_apply, Finset.sum_apply,
    Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)

/-- The legal initial ground vector is the time-zero physical gamma vector. -/
theorem geometry_legal_initial_ground {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    let v := zeroInputLift (n := n) (R := R) (basisKet (0 : Fin (clockLength n R + 1)))
    IsGroundVector (geometryLegalPath h C 0) v ∧
      gammaEmbed hn C *ᵥ v = geometryGamma hn C 0 (fun _ => 0) := by
  intro hn v
  refine ⟨geometry_zero_lift_ground h hL C 0 le_rfl (by norm_num) _
    (geometry_first_clock_ground (clockLength n R)), ?_⟩
  funext w
  rw [geometry_zero_lift_embed, Finset.sum_eq_single 0]
  · simp [basisKet]
  · intro t _ ht
    simp [basisKet, ht]
  · simp

/-- Lemma 4.6's final legal ground vector represents the normalized physical history state. -/
theorem geometry_legal_final_ground {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    let v := zeroInputLift (n := n) (R := R) (geometryUniformClock (clockLength n R))
    IsGroundVector (geometryLegalPath h C 1) v ∧
      gammaEmbed hn C *ᵥ v = geometryHistory hn C ∧ IsNormalized (geometryHistory hn C) := by
  intro hn v
  have hGround : IsGroundVector (geometryLegalPath h C 1) v :=
    geometry_zero_lift_ground h hL C 1 (by norm_num) le_rfl _
      (geometry_uniform_clock_ground (clockLength n R) hL)
  have hv := geometry_history_from_clock hn C
  refine ⟨hGround, hv, ?_⟩
  rw [← hv]
  exact (normSq_isometry _ (gamma_embed_isometry hn C) _).trans hGround.1

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
