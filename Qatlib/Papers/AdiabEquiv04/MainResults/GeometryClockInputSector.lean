/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockBits
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockInitial

@[expose] public section

/-!
# The geometric input check at each time

In [AharonovEtAl2007Adiabatic], arXiv v2, Claim 4.5 and the paragraph
after it, the input penalty counts the first-phase spin downs still
in the leftmost column. On a history whose prefix leaves those
rows untouched, their bits are the original input bits.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The first-phase sites left in the initial column are exactly the rows still to be processed. -/
theorem left_first_iff_row_unprocessed {n R : ℕ} (t : Fin (clockLength n R + 1)) (i : Fin n) :
    clockShape t (i, 0) = .first ↔ t.val ≤ i.val := by
  let r := t.val / (2 * n)
  let k := t.val % (2 * n)
  have hn := i.isLt
  have hd := Nat.mod_add_div t.val (2 * n)
  change k + 2 * n * r = t.val at hd
  change (if k ≤ n then downShape r k else upShape r (k - n)) (i, 0) = .first ↔ t.val ≤ i.val
  by_cases hr : r = 0
  · have hval : k = t.val := by simpa only [hr, Nat.mul_zero, Nat.add_zero] using hd
    by_cases hdown : k ≤ n
    · rw [ite_eq_left hdown]
      by_cases hi : i.val < k
      · simp [downShape, hr, hi, ← hval, Nat.not_le_of_gt hi]
      · have hk : k ≤ i.val := by omega
        simp [downShape, hr, hi, ← hval, hk]
    · rw [ite_eq_right hdown]
      have hnle : ¬ t.val ≤ i.val := by omega
      simp only [upShape, hr, Fin.val_zero, Nat.not_lt_zero, ite_false, ite_true]
      split <;> simp [hnle]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hm : 2 * n ≤ 2 * n * r := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * n) hrpos
    have hnle : ¬ t.val ≤ i.val := by omega
    by_cases hdown : k ≤ n
    · rw [ite_eq_left hdown]
      simp [downShape, hrpos, hnle]
    · rw [ite_eq_right hdown]
      simp [upShape, hrpos, hnle]

/-- On a valid clock sector, original bits retained in its unprocessed rows
give the suffix-weight eigenvalue in Claim 4.5. -/
theorem geometry_input_suffix_sector {n R : ℕ} (t : Fin (clockLength n R + 1))
    (bits : Fin n → Fin 2) (v : Vector (Basis n R)) (hv : InTimeSector t v)
    (hBits : ∀ word : Basis n R, v word ≠ 0 →
      ∀ i : Fin n, t.val ≤ i.val → (word (i, 0)).bit = bits i) :
    (geometryInput n R).mat *ᵥ v =
      (∑ i : Fin n, if t.val ≤ i.val then ((bits i).val : ℂ) else 0) • v := by
  have hrow (i : Fin n) :
      (basisProj (fun word : Basis n R => word (i, 0) = .down)) *ᵥ v =
        (if t.val ≤ i.val then ((bits i).val : ℂ) else 0) • v := by
    rw [basisProj_mulVec]
    funext word
    by_cases hzero : v word = 0
    · simp [hzero]
    · have hShape : shapeOf word = clockShape t := by
        by_contra h
        exact hzero (hv word h)
      have hPhase : (word (i, 0)).phase = clockShape t (i, 0) := congrFun hShape _
      by_cases hi : t.val ≤ i.val
      · have hp : (word (i, 0)).phase = .first := hPhase.trans ((left_first_iff_row_unprocessed t i).mpr hi)
        have hbit := hBits word hzero i hi
        have hValue : word (i, 0) = Particle.withBit .first (bits i) := by
          rw [← particle_with_phase_bit (word (i, 0)), hp, hbit]
        by_cases hb : bits i = 0
        · simp [hi, hValue, Particle.withBit, hb]
        · have hb' : bits i = 1 := Fin.eq_one_of_ne_zero _ hb
          simp [hi, hValue, Particle.withBit, hb']
      · have hDown : word (i, 0) ≠ .down := by
          intro h
          apply hi
          apply (left_first_iff_row_unprocessed t i).mp
          rw [h] at hPhase
          exact hPhase.symm
        simp [hi, hDown]
  change (∑ i : Fin n, basisProj (fun word : Basis n R => word (i, 0) = .down)) *ᵥ v = _
  rw [Matrix.sum_mulVec]
  simp only [hrow, Finset.sum_smul]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
