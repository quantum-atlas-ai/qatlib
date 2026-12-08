/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabBounds06.MainResults.SharpNorm
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction

@[expose] public section

/-!
# First-order spectral projection estimates on the clock path

For [AharonovEtAl2007Adiabatic], Claim 3.9, a differentiable ground-state
projection for the reduced clock Hamiltonian has a pointwise derivative
given by the reduced resolvent. The spectral-band estimates of
[JansenRuskaiSeiler2007] then control the projection derivative and
the commutator solution by the first and second inverse powers of the gap.
The differentiability of the ground-state projection and the derivative
bound for the commutator solution are separate obligations.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
open Qatlib.Papers.AdiabBounds06.MainResults
open Qatlib.Papers.AdiabEquiv04.MainResults.Model (HS0 S0Init S0Final Hamiltonian)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The derivative of a differentiable projection commuting with the
Hamiltonian is the twiddle of the Hamiltonian derivative at a single
isolated eigenvalue. The two differentiated identities are needed
only on a neighbourhood of the parameter. -/
theorem projection_derivative_eq_twiddle {n : ℕ}
    (H P : ℝ → Matrix (Fin n) (Fin n) ℂ) (Hdot Pdot : Matrix (Fin n) (Fin n) ℂ)
    (s : ℝ) (D : BandData (H s)) (hSingle : D.m = 1) (hAt : P s = D.P)
    (hH : HasDerivAt H Hdot s) (hP : HasDerivAt P Pdot s)
    (hProj : ∀ᶠ u in 𝓝 s, P u * P u = P u)
    (hComm : ∀ᶠ u in 𝓝 s, H u * P u = P u * H u) :
    Pdot = D.twiddle Hdot := by
  let j : Fin D.m := ⟨0, by omega⟩
  have hj (k : Fin D.m) : k = j := by
    apply Fin.ext
    have hk := k.isLt
    change k.val = 0
    omega
  have hPj : D.Pj j = D.P := by
    rw [← D.Pj_sum, Finset.sum_eq_single j]
    · intro k _ hk
      exact (hk (hj k)).elim
    · simp
  let R := D.Rhat j
  let a : ℂ := (D.lam j : ℂ)
  have hp : D.P * D.P = D.P := D.P_proj.1
  have hPH : D.P * H s = a • D.P := by
    simpa only [hPj] using D.Pj_H j
  have hHP : H s * D.P = a • D.P := by
    simpa only [hPj] using D.H_Pj j
  have hRH : R * H s = a • R + (1 - D.P) := D.Rhat_mul_H j
  have hHR : H s * R = a • R + (1 - D.P) := D.H_mul_Rhat j
  have hRP : R * D.P = 0 := D.Rhat_mul_P j
  have hPR : D.P * R = 0 := D.P_mul_Rhat j
  have hDp : Pdot * D.P + D.P * Pdot = Pdot := by
    have hh := (hP.mul hP).unique (hP.congr_of_eventuallyEq hProj)
    simpa only [hAt] using hh
  have hD : Hdot * D.P + H s * Pdot = Pdot * H s + D.P * Hdot := by
    have hh := (hH.mul hP).unique ((hP.mul hH).congr_of_eventuallyEq hComm)
    simpa only [hAt] using hh
  have hLeft : (1 - D.P) * Pdot * D.P = -(R * Hdot * D.P) := by
    have h := congrArg (fun Y : Matrix (Fin n) (Fin n) ℂ => R * Y * D.P) hD
    have hfirst : R * (Hdot * D.P + H s * Pdot) * D.P =
        R * Hdot * D.P + a • (R * Pdot * D.P) + (1 - D.P) * Pdot * D.P := by
      calc
        _ = R * Hdot * (D.P * D.P) + (R * H s) * Pdot * D.P := by noncomm_ring
        _ = _ := by rw [hp, hRH, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, add_assoc]
    have hsecond : R * (Pdot * H s + D.P * Hdot) * D.P =
        a • (R * Pdot * D.P) := by
      calc
        _ = R * Pdot * (H s * D.P) + (R * D.P) * Hdot * D.P := by noncomm_ring
        _ = _ := by rw [hHP, hRP, zero_mul, zero_mul, add_zero, Matrix.mul_smul]
    rw [hfirst, hsecond] at h
    calc
      _ = (R * Hdot * D.P + a • (R * Pdot * D.P) + (1 - D.P) * Pdot * D.P) -
          (R * Hdot * D.P + a • (R * Pdot * D.P)) := by abel
      _ = _ := by rw [h]; abel
  have hRight : D.P * Pdot * (1 - D.P) = -(D.P * Hdot * R) := by
    have h := congrArg (fun Y : Matrix (Fin n) (Fin n) ℂ => D.P * Y * R) hD
    have hfirst : D.P * (Hdot * D.P + H s * Pdot) * R =
        a • (D.P * Pdot * R) := by
      calc
        _ = D.P * Hdot * (D.P * R) + (D.P * H s) * Pdot * R := by noncomm_ring
        _ = _ := by rw [hPH, hPR, mul_zero, zero_add, Matrix.smul_mul, Matrix.smul_mul]
    have hsecond : D.P * (Pdot * H s + D.P * Hdot) * R =
        a • (D.P * Pdot * R) + D.P * Pdot * (1 - D.P) + D.P * Hdot * R := by
      calc
        _ = D.P * Pdot * (H s * R) + (D.P * D.P) * Hdot * R := by noncomm_ring
        _ = _ := by rw [hp, hHR, mul_add, Matrix.mul_smul]
    rw [hfirst, hsecond] at h
    calc
      _ = (a • (D.P * Pdot * R) + D.P * Pdot * (1 - D.P) + D.P * Hdot * R) -
          (a • (D.P * Pdot * R) + D.P * Hdot * R) := by abel
      _ = _ := by rw [← h]; abel
  have hdiag : D.P * Pdot * D.P = 0 := by
    have h := congrArg (fun Y => D.P * Y) hDp
    rw [mul_add, ← mul_assoc D.P Pdot, ← mul_assoc D.P D.P, hp] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  have hsplit : (1 - D.P) * Pdot * D.P + D.P * Pdot * (1 - D.P) = Pdot := by
    calc
      _ = (Pdot * D.P + D.P * Pdot) - (D.P * Pdot * D.P + D.P * Pdot * D.P) := by
        noncomm_ring
      _ = _ := by rw [hdiag, add_zero, sub_zero, hDp]
  rw [D.twiddle_eq_sum_resolvents, Finset.sum_eq_single j]
  · rw [hPj]
    change Pdot = -(D.P * Hdot * R + R * Hdot * D.P)
    rw [← hsplit, hLeft, hRight]
    abel
  · intro k _ hk
    exact (hk (hj k)).elim
  · simp

/-- The affine clock path has a constant derivative equal to its endpoint drive. -/
theorem reduced_clock_path_hasDerivAt (L : ℕ) (s : ℝ) :
    HasDerivAt (fun u => (HS0 L u).mat) (S0Final L - S0Init L) s := by
  have h : HasDerivAt (fun u : ℝ => S0Init L + u • (S0Final L - S0Init L))
      (S0Final L - S0Init L) s := by
    simpa using ((hasDerivAt_id s).smul_const (S0Final L - S0Init L)).const_add (S0Init L)
  convert h using 1
  funext u
  ext i j
  simp [HS0, Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul, Matrix.smul_apply,
    Complex.real_smul]
  ring

/-- At a point on the reduced clock path, a differentiable projection onto a
single isolated eigenvalue gives an explicit commutator solution. The wave
operator's two pointwise norm inputs come from the gap and the actual clock drive. -/
theorem reduced_clock_projection_bounds (L : ℕ) (s : ℝ)
    (P : ℝ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (Pdot : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (D : BandData (HS0 L s).mat) (hSingle : D.m = 1) (hAt : P s = D.P)
    (hP : HasDerivAt P Pdot s) (hProj : ∀ᶠ u in 𝓝 s, P u * P u = P u)
    (hComm : ∀ᶠ u in 𝓝 s, (HS0 L u).mat * P u = P u * (HS0 L u).mat) :
    commutator (HS0 L s).mat (-D.twiddle Pdot) = commutator Pdot (P s) ∧
      ‖Pdot‖ ≤ ‖S0Final L - S0Init L‖ / D.g ∧
      ‖-D.twiddle Pdot‖ ≤ ‖S0Final L - S0Init L‖ / D.g ^ 2 ∧
      ‖commutator Pdot (P s)‖ ≤ 2 * ‖S0Final L - S0Init L‖ / D.g := by
  have hD := projection_derivative_eq_twiddle
    (fun u => (HS0 L u).mat) P (S0Final L - S0Init L) Pdot s D hSingle hAt
    (reduced_clock_path_hasDerivAt L s) hP hProj hComm
  have hPd : ‖Pdot‖ ≤ ‖S0Final L - S0Init L‖ / D.g := by
    rw [hD]
    simpa only [hSingle, Nat.cast_one, Real.sqrt_one, one_mul] using
      twiddle_norm_sharp D (S0Final L - S0Init L)
  refine ⟨?_, hPd, ?_, ?_⟩
  · have hsign :
        commutator (HS0 L s).mat (-D.twiddle Pdot) =
          -commutator (HS0 L s).mat (D.twiddle Pdot) := by
      unfold Qatlib.Papers.AdiabBounds06.MainResults.commutator
      noncomm_ring
    rw [hsign, D.commutator_H_twiddle Pdot, neg_sub, hAt]
    rfl
  · rw [norm_neg, hD]
    simpa only [hSingle, Nat.cast_one, one_mul] using
      twiddle_twiddle_norm D (S0Final L - S0Init L)
  · rw [Qatlib.Papers.AdiabBounds06.MainResults.commutator, hAt]
    have hp := isProj_norm_le_one D.P_proj
    calc
      _ ≤ ‖Pdot * D.P‖ + ‖D.P * Pdot‖ := norm_sub_le _ _
      _ ≤ ‖Pdot‖ + ‖Pdot‖ := add_le_add
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp))
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
      _ ≤ 2 * ‖S0Final L - S0Init L‖ / D.g := by
        rw [mul_div_assoc, two_mul]
        exact add_le_add hPd hPd

end Qatlib.Papers.AdiabEquiv04.MainResults
