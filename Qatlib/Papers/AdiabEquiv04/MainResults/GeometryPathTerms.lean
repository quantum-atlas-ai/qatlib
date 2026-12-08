/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryGammaPhysical
public import Qatlib.Papers.AdiabEquiv04.MainResults.EarlyClockGap

@[expose] public section

/-!
# The three unpenalized terms of the geometrical path

[AharonovEtAl2007Adiabatic], §§4.4–4.5, give a clock initialization
projector, the input penalty at every clock slice, and half the sum
of the physical propagation terms. Compression in the actual gamma
basis recovers the one-dimensional clock endpoints and the
time-dependent input penalty.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The number of one bits in the suffix that remains unprocessed at the indicated time. -/
def suffixWeight {n : ℕ} (x : CompBasis n) (t : ℕ) : ℕ :=
  ∑ i : Fin n, if t ≤ i.val then (x i).val else 0

/-- The half-sum appearing in the physical final Hamiltonian. -/
def geometryPropagation {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) :
    Hamiltonian (Basis n R) :=
  Hamiltonian.realSmul (1 / 2)
    ⟨∑ l : Fin (clockLength n R), (propagationAt h C l).mat,
      matSum_isHermitian _ (fun l => (propagationAt h C l).herm)⟩

/-- A physical eigenvalue on each gamma column gives the corresponding compressed diagonal. -/
theorem gamma_compression_diagonal {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (H : Hamiltonian (Basis n R)) (d : HistoryCoord n R → ℂ)
    (hd : ∀ a : HistoryCoord n R, H.mat *ᵥ geometryGamma hn C a.1 a.2 =
      d a • geometryGamma hn C a.1 a.2) :
    (gammaEmbed hn C)ᴴ * H.mat * gammaEmbed hn C = diagonal d := by
  have he : H.mat * gammaEmbed hn C = gammaEmbed hn C * diagonal d := by
    ext w a
    rw [Matrix.mul_diagonal]
    have hv := congrFun (hd a) w
    change (H.mat * gammaEmbed hn C) w a = d a * gammaEmbed hn C w a at hv
    rw [hv, mul_comm]
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, gamma_embed_isometry, Matrix.one_mul]

/-- The actual top-left initialization term has the one-dimensional clock diagonal. -/
theorem gamma_clock_init {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) :
    (gammaEmbed hn C)ᴴ * (geometryClockInit (R := R) hn).mat * gammaEmbed hn C =
      diagonal (fun a : HistoryCoord n R => if a.1.val = 0 then (0 : ℂ) else 1) := by
  apply gamma_compression_diagonal
  intro a
  exact geometry_clock_init_sector hn a.1 _ (geometry_gamma_sector hn C a.1 a.2)

/-- The actual left-column input penalty retains its nonzero suffix contributions. -/
theorem gamma_input {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) :
    (gammaEmbed hn C)ᴴ * (geometryInput n R).mat * gammaEmbed hn C =
      diagonal (fun a : HistoryCoord n R => (suffixWeight a.2 a.1.val : ℂ)) := by
  apply gamma_compression_diagonal
  intro a
  simpa only [suffixWeight, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using
    geometry_gamma_input_eigen hn C a.1 a.2

/-- Each scalar clock edge is the Gram contribution of one row of the incidence matrix. -/
theorem path_edge_gram {L : ℕ} (l : Fin L) (i j : Fin (L + 1)) :
    pathEdge l.castSucc l.succ i j = star (clockDiff L l i) * clockDiff L l j := by
  have hne : l.castSucc ≠ l.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  by_cases hi : i = l.castSucc <;> by_cases hj : j = l.castSucc <;>
    by_cases hi' : i = l.succ <;> by_cases hj' : j = l.succ <;>
    simp [pathEdge, clockDiff, hi, hj, hi', hj', hne, Ne.symm hne, eq_comm]

/-- Half the sum of the scalar edge matrices gives the actual one-dimensional final endpoint. -/
theorem path_edge_sum_final {L : ℕ} (hL : 1 ≤ L) (i j : Fin (L + 1)) :
    (1 / 2 : ℂ) * (∑ l : Fin L, pathEdge l.castSucc l.succ i j) = S0Final L i j := by
  rw [final_eq_gram L hL]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact congrArg _ (Finset.sum_congr rfl (fun l _ => path_edge_gram l i j))

/-- Compression of the physical propagation half-sum is the path Laplacian on each input label. -/
theorem gamma_propagation_sum {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (t u : Fin (clockLength n R + 1)) (x y : CompBasis n) :
    let E := gammaEmbed (Nat.lt_of_lt_of_le (by decide : 0 < 2) h) C
    (Eᴴ * (geometryPropagation h C).mat * E) (t, x) (u, y) =
      if x = y then S0Final (clockLength n R) t u else 0 := by
  intro E
  change (Eᴴ * (((1 / 2 : ℝ) : ℂ) •
    (∑ l : Fin (clockLength n R), (propagationAt h C l).mat)) * E) (t, x) (u, y) = _
  rw [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by norm_num, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  calc
    _ = (1 / 2 : ℂ) * (∑ l : Fin (clockLength n R),
        if x = y then pathEdge l.castSucc l.succ t u else 0) :=
      congrArg _ (Finset.sum_congr rfl (fun l _ => physical_propagation_gamma_entry h C l t u x y))
    _ = _ := by
      by_cases he : x = y
      · simp only [he, ite_true]
        exact path_edge_sum_final hL t u
      · simp [he]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
