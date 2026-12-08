/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryTransferNorm
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLegalPath
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeNorm

@[expose] public section

/-!
# The unpenalized geometrical Hamiltonian on the entire lattice

The proof of [AharonovEtAl2007Adiabatic], Lemma 4.7, needs a
bound on the full-space coupling. The actual physical clock
and input projectors and all gate directions are contractive
before summing the propagation terms.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Concepts.BlockEncoding.Encoding (unitary_norm_le_one)

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The norm of a coordinate projection is at most one on the entire physical space. -/
theorem physical_projector_norm {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Prop) [DecidablePred P] : ‖basisProj P‖ ≤ 1 := by
  have he : basisProj P = diagonal (fun x => if P x then (1 : ℂ) else 0) := by
    ext x y
    by_cases h : x = y <;> simp [basisProj, h]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro x
  split_ifs <;> norm_num

/-- The four physical contributions to a propagation term have total norm at most four. -/
private theorem propagation_sum_norm {I : Type} [Fintype I] [DecidableEq I]
    (P Q F : Matrix I I ℂ) (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (hf : ‖F‖ ≤ 1) :
    ‖P + Q + F + Fᴴ‖ ≤ 4 := by
  have h₁ := norm_add_le P Q
  have h₂ := norm_add_le (P + Q) F
  have h₃ := norm_add_le (P + Q + F) Fᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at h₃
  linarith

/-- Every actual downward propagation term, including the first one-site gate, has norm at most four. -/
theorem physical_downward_norm {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R) :
    ‖(s.propagation C).mat‖ ≤ 4 := by
  classical
  have hf : ‖s.forwardTransfer C‖ ≤ 1 := by
    unfold DownwardStep.forwardTransfer
    split
    · rename_i h
      have hne : s.prevSite ≠ s.site := by
        intro he
        have hv := congrArg (fun p : Site n R => p.1.val) he
        change s.row.val - 1 = s.row.val at hv
        omega
      exact (pair_transfer_norm _ _ hne _).trans (unitary_norm_le_one (C.adjacent s.round s.row h).property)
    · exact (top_transfer_norm _ _).trans (unitary_norm_le_one (C.top s.round).property)
  change ‖s.beforeProjector + s.afterProjector + s.forwardTransfer C + (s.forwardTransfer C)ᴴ‖ ≤ 4
  exact propagation_sum_norm _ _ _ (physical_projector_norm _) (physical_projector_norm _) hf

/-- Every actual return propagation term has norm at most four on the whole lattice. -/
theorem physical_return_norm {n R : ℕ} (s : ReturnStep n R) : ‖s.propagation.mat‖ ≤ 4 := by
  classical
  have h := propagation_sum_norm s.beforeProjector s.afterProjector (-s.forwardTransfer)
    (physical_projector_norm _) (physical_projector_norm _) (by simpa only [norm_neg] using return_transfer_norm s)
  simpa only [ReturnStep.propagation, sub_eq_add_neg, Matrix.conjTranspose_neg] using h

/-- The clock initialization norm is at most one. -/
theorem physical_clock_init_norm {n R : ℕ} (h : 0 < n) :
    ‖(geometryClockInit (R := R) h).mat‖ ≤ 1 :=
  physical_projector_norm _

/-- The complete input penalty is a sum of n coordinate projections. -/
theorem physical_input_norm (n R : ℕ) : ‖(geometryInput n R).mat‖ ≤ (n : ℝ) := by
  let P (i : Fin n) := basisProj (fun w : Basis n R => w (i, 0) = .down)
  change ‖∑ i : Fin n, P i‖ ≤ (n : ℝ)
  calc
    _ ≤ ∑ i : Fin n, ‖P i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => physical_projector_norm _)
    _ = _ := by simp

/-- The unpenalized geometrical path is bounded by n plus twice the gate count. -/
theorem geometry_base_path_norm {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖(geometryBasePath h C s).mat‖ ≤ (n : ℝ) + 2 * clockLength n R := by
  let L := clockLength n R
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  let S := ∑ l : Fin L, (propagationAt h C l).mat
  let A := (geometryClockInit (R := R) hn).mat
  let B := (geometryPropagation h C).mat
  let P := (geometryInput n R).mat
  have hterm (l : Fin L) : ‖(propagationAt h C l).mat‖ ≤ 4 := by
    unfold propagationAt
    split
    · exact physical_downward_norm _ C
    · exact physical_return_norm _
  have hsum : ‖S‖ ≤ 4 * (L : ℝ) := by
    calc
      _ ≤ ∑ l : Fin L, ‖(propagationAt h C l).mat‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin L, (4 : ℝ) := Finset.sum_le_sum (fun l _ => hterm l)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hB : ‖B‖ ≤ 2 * (L : ℝ) := by
    change ‖(((1 / 2 : ℝ) : ℂ) • S)‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith
  have hA : ‖A‖ ≤ 2 * (L : ℝ) :=
    (physical_clock_init_norm hn).trans (by exact_mod_cast (show 1 ≤ 2 * L by omega))
  have hp := physical_input_norm n R
  have hco : 0 ≤ 1 - s := sub_nonneg.mpr hs'
  change ‖(((1 - s : ℝ) : ℂ) • A + (s : ℂ) • B) + P‖ ≤ (n : ℝ) + 2 * L
  calc
    _ ≤ ‖((1 - s : ℝ) : ℂ) • A + (s : ℂ) • B‖ + ‖P‖ := norm_add_le _ _
    _ ≤ ‖((1 - s : ℝ) : ℂ) • A‖ + ‖(s : ℂ) • B‖ + ‖P‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = (1 - s) * ‖A‖ + s * ‖B‖ + ‖P‖ := by
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hco, abs_of_nonneg hs]
    _ ≤ (1 - s) * (2 * L) + s * (2 * L) + n := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA hco)
        (mul_le_mul_of_nonneg_left hB hs)) hp
    _ = _ := by ring

/-- The complete physical off-diagonal coupling has the uniform explicit bound used in Lemma 4.7. -/
theorem geometry_cross_bound {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (x y : Vector (Basis n R)) :
    |((star x) ⬝ᵥ ((geometryBasePath h C s).mat *ᵥ y)).re| ≤
      ((n : ℝ) + 2 * clockLength n R) * Real.sqrt (normSq x) * Real.sqrt (normSq y) :=
  (absolute_rayleigh_cross_le _ x y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (geometry_base_path_norm h hL C s hs hs') (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
