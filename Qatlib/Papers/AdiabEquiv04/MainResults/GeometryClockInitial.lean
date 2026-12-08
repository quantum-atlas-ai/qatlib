/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Pi
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.SpectralBasics
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockTime

@[expose] public section

/-!
# The left-boundary penalties on the legal clock sectors

[AharonovEtAl2007Adiabatic], arXiv v2, §4.4, describes these two
operators using the top-left site and the leftmost column. Here these
are in column zero, following the explicit grid numbering of §4.2.
The calculation of the initial sectors is independent of the clock
penalty and any added boundary exclusions.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The top-left clock test projects onto the complement of the first phase. -/
def geometryClockInit {n R : ℕ} (hn : 0 < n) : Hamiltonian (Basis n R) := by
  let P (word : Basis n R) := (word (⟨0, hn⟩, 0)).phase ≠ .first
  exact ⟨basisProj P, basisProj_isHermitian P⟩

/-- The input check counts first-phase spin downs in the leftmost column. -/
def geometryInput (n R : ℕ) : Hamiltonian (Basis n R) :=
  ⟨∑ i : Fin n, basisProj (fun word : Basis n R => word (i, 0) = .down),
    matSum_isHermitian _ fun i => basisProj_isHermitian (fun word : Basis n R => word (i, 0) = .down)⟩

/-- The top-left site is in the first phase exactly at the zero clock time. -/
theorem top_left_first_iff_zero {n R : ℕ} (hn : 0 < n) (t : Fin (clockLength n R + 1)) :
    clockShape t (⟨0, hn⟩, 0) = .first ↔ t.val = 0 := by
  let r := t.val / (2 * n)
  let k := t.val % (2 * n)
  have hbase : 0 < 2 * n := by omega
  have hk : k < 2 * n := Nat.mod_lt _ hbase
  have hd := Nat.mod_add_div t.val (2 * n)
  change k + 2 * n * r = t.val at hd
  change (if k ≤ n then downShape r k else upShape r (k - n)) (⟨0, hn⟩, 0) = .first ↔ t.val = 0
  by_cases hr : r = 0
  · have hval : k = t.val := by simpa only [hr, Nat.mul_zero, Nat.add_zero] using hd
    by_cases hdown : k ≤ n
    · rw [ite_eq_left hdown]
      by_cases h0 : 0 < k
      · simp [downShape, hr, h0, ← hval, Nat.ne_of_gt h0]
      · have hzero : k = 0 := by omega
        simp [downShape, hr, hzero, ← hval]
    · rw [ite_eq_right hdown]
      have hcut : 0 < n - (k - n) := by omega
      have hnonzero : k ≠ 0 := by omega
      simp [upShape, hr, hcut, ← hval, hnonzero]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have htime : t.val ≠ 0 := by
      intro h
      apply hr
      simp [r, h]
    by_cases hdown : k ≤ n
    · rw [ite_eq_left hdown]
      simp [downShape, hrpos, htime]
    · rw [ite_eq_right hdown]
      simp [upShape, hrpos, htime]

/-- A vector in one clock sector has coordinates only on its prescribed shape. -/
def InTimeSector {n R : ℕ} (t : Fin (clockLength n R + 1)) (v : Vector (Basis n R)) : Prop :=
  ∀ word : Basis n R, shapeOf word ≠ clockShape t → v word = 0

/-- Claim 4.3 on the actual site projector and every vector of a legal time sector. -/
theorem geometry_clock_init_sector {n R : ℕ} (hn : 0 < n) (t : Fin (clockLength n R + 1))
    (v : Vector (Basis n R)) (hv : InTimeSector t v) :
    ((geometryClockInit (R := R) hn).mat) *ᵥ v = (if t.val = 0 then (0 : ℂ) else 1) • v := by
  change (basisProj (fun word : Basis n R => (word (⟨0, hn⟩, 0)).phase ≠ .first)) *ᵥ v = _
  rw [basisProj_mulVec]
  funext word
  by_cases hshape : shapeOf word = clockShape t
  · have hsite : (word (⟨0, hn⟩, 0)).phase = clockShape t (⟨0, hn⟩, 0) := congrFun hshape _
    have hphase : (word (⟨0, hn⟩, 0)).phase = .first ↔ t.val = 0 := by
      rw [hsite]
      exact top_left_first_iff_zero hn t
    by_cases h : t.val = 0
    · simp [h, hphase.mpr h]
    · have hnot : (word (⟨0, hn⟩, 0)).phase ≠ .first := fun h' => h (hphase.mp h')
      simp [h, hnot]
  · rw [Pi.smul_apply, hv word hshape, smul_zero]
    split <;> rfl

/-- The geometric input penalty at time zero has the source Hamming-weight eigenvalue. -/
theorem geometry_input_zero_ket {n R : ℕ} (bits : Fin n → Fin 2) :
    let word : Basis n R := placeBits (clockShape 0) bits
    (geometryInput n R).mat *ᵥ basisKet word =
      (∑ i : Fin n, (bits i).val : ℂ) • basisKet word := by
  intro word
  have hsite (i : Fin n) : word (i, 0) = Particle.withBit .first (bits i) := by
    simp [word, placeBits, clockShape, downShape]
  have hrow (i : Fin n) :
      (basisProj (fun v : Basis n R => v (i, 0) = .down)) *ᵥ basisKet word =
        ((bits i).val : ℂ) • basisKet word := by
    rw [basisProj_mulVec]
    funext v
    by_cases he : v = word
    · subst v
      by_cases hb : bits i = 0
      · simp [hsite, Particle.withBit, hb, basisKet]
      · have ho : bits i = 1 := Fin.eq_one_of_ne_zero _ hb
        simp [hsite, Particle.withBit, ho, basisKet]
    · rw [Pi.smul_apply, show basisKet word v = 0 by simp [basisKet, he], smul_zero]
      split <;> rfl
  change (∑ i : Fin n, basisProj (fun v : Basis n R => v (i, 0) = .down)) *ᵥ basisKet word = _
  rw [Matrix.sum_mulVec]
  simp only [hrow, Finset.sum_smul]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
