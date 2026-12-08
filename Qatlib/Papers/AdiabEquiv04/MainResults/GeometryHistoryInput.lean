/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrangedCircuit
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockInputSector

@[expose] public section

/-!
# The geometric input penalty on the actual circuit history

[AharonovEtAl2007Adiabatic], arXiv v2, Claim 4.5, uses that a prefix
of the downward sweep leaves the original bits in its unprocessed
rows. The logical matrix entries enforce this, and the legal shape
identifies those rows in the physical leftmost column.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

namespace ArrangedCircuit

/-- A downward step cannot change any later row of that round. -/
theorem round_untouched_row {n R : ℕ} (C : ArrangedCircuit n R) (r : Fin R)
    (k : Fin (2 * n)) (i : Fin n) (hki : k.val < i.val) (x y : CompBasis n) (hne : x i ≠ y i) :
    C.roundMatrix r k x y = 0 := by
  unfold roundMatrix
  split
  · rename_i h0
    unfold oneRowMatrix
    apply ite_eq_right
    intro hAgree
    apply hne
    apply hAgree i
    intro hi
    have hv : i.val = 0 := congrArg Fin.val hi
    omega
  · split
    · unfold gateMatrix
      apply ite_eq_right
      intro hAgree
      have hPrev : i ≠ previousRow (⟨k.val, by have := i.isLt; omega⟩ : Fin n) := by
        intro h
        have hv : i.val = k.val - 1 := congrArg Fin.val h
        omega
      have hCurrent : i.val ≠ k.val := by omega
      exact hne (hAgree i hPrev (fun hi => hCurrent (congrArg Fin.val hi)))
    · have hxy : x ≠ y := fun he => hne (congrFun he i)
      simp [hxy]

/-- A sequential gate before the first processing of a row preserves that row's bit. -/
theorem gate_before_row_zero {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ)
    (i : Fin n) (hki : k < i.val) (x y : CompBasis n) (hne : x i ≠ y i) :
    C.gateMatrixAt k x y = 0 := by
  unfold gateMatrixAt
  split
  · apply C.round_untouched_row
    · change k % (2 * n) < i.val
      have hmod : k < 2 * n := by have := i.isLt; omega
      rw [Nat.mod_eq_of_lt hmod]
      exact hki
    · exact hne
  · have hxy : x ≠ y := fun he => hne (congrFun he i)
    simp [hxy]

/-- After any prefix, every row that has yet to be processed retains its incoming bit. -/
theorem prefix_untouched_rows {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ)
    (i : Fin n) (x y : CompBasis n) (hki : k ≤ i.val) (hne : x i ≠ y i) :
    C.prefixMatrix k x y = 0 := by
  induction k generalizing x y with
  | zero =>
    have hxy : x ≠ y := fun he => hne (congrFun he i)
    simp [prefixMatrix, hxy]
  | succ k ih =>
    rw [prefixMatrix, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : x i = z i
    · rw [ih z y (by omega) (fun he => hne (h.trans he)), mul_zero]
    · rw [C.gate_before_row_zero k i (by omega) x z h, zero_mul]

/-- The actual arranged prefix on one computational input word. -/
def logicalHistory {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ) (bits : CompBasis n) :
    Vector (CompBasis n) :=
  C.prefixMatrix k *ᵥ basisKet bits

/-- A prefix amplitude on a computational input is the corresponding matrix entry. -/
theorem logical_history_coord {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ) (bits out : CompBasis n) :
    C.logicalHistory k bits out = C.prefixMatrix k out bits := by
  rw [logicalHistory, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single bits]
  · simp [basisKet]
  · intro other _ h
    simp [basisKet, h]
  · simp

end ArrangedCircuit

/-- Extend a logical vector onto the actual physical words of one time sector. -/
def liftToTime {n R : ℕ} (hn : 0 < n) (t : Fin (clockLength n R + 1)) (v : Vector (CompBasis n)) :
    Vector (Basis n R) := by
  classical
  exact fun word => if hw : shapeOf word = clockShape t then
    v ((shapeFiberEquiv (clock_shape_legal hn t)).symm ⟨word, hw⟩)
  else 0

/-- The physical history vector with the source shape and the arranged prefix amplitudes. -/
def geometryGamma {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (t : Fin (clockLength n R + 1)) (bits : CompBasis n) : Vector (Basis n R) :=
  liftToTime hn t (C.logicalHistory t.val bits)

/-- The history vector vanishes on all shapes other than its time's shape. -/
theorem geometry_gamma_sector {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (t : Fin (clockLength n R + 1)) (bits : CompBasis n) :
    InTimeSector t (geometryGamma hn C t bits) := by
  intro word h
  classical
  simp [geometryGamma, liftToTime, h]

/-- Claim 4.5 gives the original suffix Hamming weight on each actual geometric history vector. -/
theorem geometry_gamma_input_eigen {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (t : Fin (clockLength n R + 1)) (bits : CompBasis n) :
    (geometryInput n R).mat *ᵥ geometryGamma hn C t bits =
      (∑ i : Fin n, if t.val ≤ i.val then ((bits i).val : ℂ) else 0) • geometryGamma hn C t bits := by
  apply geometry_input_suffix_sector t bits _ (geometry_gamma_sector hn C t bits)
  intro word hw i hi
  classical
  have hshape : shapeOf word = clockShape t := by
    by_contra h
    exact hw (geometry_gamma_sector hn C t bits word h)
  let decoded := (shapeFiberEquiv (clock_shape_legal hn t)).symm ⟨word, hshape⟩
  have hAmp : C.logicalHistory t.val bits decoded ≠ 0 := by
    simpa only [geometryGamma, liftToTime, dite_eq_left hshape] using hw
  rw [C.logical_history_coord] at hAmp
  have hBit : decoded i = bits i := by
    by_contra h
    exact hAmp (C.prefix_untouched_rows t.val i decoded bits hi h)
  have hFirst := (left_first_iff_row_unprocessed t i).mpr hi
  have hActive : (clockShape t (i, 0)).Active := Or.inl hFirst
  have hSite := (active_column_spec (clock_shape_legal hn t) i).2 0 hActive
  change (word (i, activeColumn (clock_shape_legal hn t) i)).bit = bits i at hBit
  rwa [← hSite] at hBit

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
