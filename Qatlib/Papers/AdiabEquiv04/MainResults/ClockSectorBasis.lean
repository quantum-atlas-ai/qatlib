/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockIllegalPenalty
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockSectorInput

@[expose] public section

/-!
# Orthonormal input-sector coordinates of the legal-clock space

[AharonovEtAl2007Adiabatic], Claim 3.13, printed p. 16, decomposes the
legal-clock space into history sectors indexed by the initial input word.
The basis change applies the circuit prefix at each unary clock time.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Apply the circuit prefix to the computational word at each legal clock time. -/
def sectorChange {n L : ℕ} (gates : GateSeq n) :
    Matrix (LegalClockBasis n L) (LegalClockBasis n L) ℂ :=
  fun p q => if p.2 = q.2 then prefixU gates q.2 p.1 q.1 else 0

/-- The time-dependent circuit prefix is a unitary change of legal-clock basis. -/
theorem sector_change_isometry {n L : ℕ} (gates : GateSeq n) :
    (sectorChange (L := L) gates)ᴴ * sectorChange gates = 1 := by
  ext p q
  obtain ⟨x, t⟩ := p
  obtain ⟨y, u⟩ := q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases htu : t = u
  · subst u
    have hs (z : CompBasis n) :
        (∑ v : Fin (L + 1), (sectorChange gates)ᴴ (x, t) (z, v) *
          sectorChange gates (z, v) (y, t)) =
          star (prefixU gates t z x) * prefixU gates t z y := by
      rw [Finset.sum_eq_single t]
      · simp [Matrix.conjTranspose_apply, sectorChange]
      · intro v _ hv
        simp [Matrix.conjTranspose_apply, sectorChange, hv]
      · simp
    simp_rw [hs]
    have hU := (Matrix.mem_unitaryGroup_iff').mp (prefix_unitary gates t)
    rw [Matrix.star_eq_conjTranspose] at hU
    have h := congrFun (congrFun hU x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [Matrix.conjTranspose_apply, Prod.mk.injEq, and_true] using h
  · have hne : (x, t) ≠ (y, u) := fun he => htu (congrArg Prod.snd he)
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v = t
    · subst v
      simp [Matrix.conjTranspose_apply, sectorChange, htu]
    · simp [Matrix.conjTranspose_apply, sectorChange, hv]

/-- The physical columns formed by the prefix histories of all input words. -/
def sectorBasis {n L : ℕ} (gates : GateSeq n) :
    Matrix (TotalBasis n L) (LegalClockBasis n L) ℂ :=
  fun p q => sectorHist gates q.1 q.2 p

/-- The physical input-sector basis is the legal inclusion composed with the unitary prefix change. -/
theorem sector_basis_eq {n L : ℕ} (gates : GateSeq n) :
    sectorBasis (L := L) gates = legalClockEmbed n L * sectorChange gates := by
  ext p q
  obtain ⟨b, c⟩ := p
  obtain ⟨x, t⟩ := q
  change sectorHist gates x t (b, c) = ∑ z : LegalClockBasis n L,
    legalClockEmbed n L (b, c) z * sectorChange gates z (x, t)
  rw [Fintype.sum_prod_type]
  have hs (y : CompBasis n) :
      (∑ v : Fin (L + 1), legalClockEmbed n L (b, c) (y, v) *
        sectorChange gates (y, v) (x, t)) =
        if b = y ∧ c = legalClock L t then prefixU gates t y x else 0 := by
    rw [Finset.sum_eq_single t]
    · by_cases h : b = y ∧ c = legalClock L t
      · simp [sectorChange, legalClockEmbed, legalClockCoord, h]
      · simp [sectorChange, legalClockEmbed, legalClockCoord, h]
    · intro v _ hv
      simp [sectorChange, hv]
    · simp
  simp_rw [hs]
  rw [Finset.sum_eq_single b]
  · simp [sectorHist, clockTagged, Matrix.mulVec, dotProduct, basisKet]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- The physical input-sector basis has unit-norm, pairwise orthogonal columns. -/
theorem sector_basis_isometry {n L : ℕ} (gates : GateSeq n) :
    (sectorBasis (L := L) gates)ᴴ * sectorBasis (L := L) gates = 1 := by
  let V := legalClockEmbed n L
  let U := sectorChange (L := L) gates
  have hV : Vᴴ * V = 1 := legal_clock_embed_isometry n L
  have hU : Uᴴ * U = 1 := sector_change_isometry gates
  have hB : sectorBasis (L := L) gates = V * U := sector_basis_eq gates
  rw [hB, Matrix.conjTranspose_mul]
  change (Uᴴ * Vᴴ) * (V * U) = 1
  calc
    _ = Uᴴ * ((Vᴴ * V) * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, Matrix.one_mul, hU]

end Qatlib.Papers.AdiabEquiv04.MainResults
