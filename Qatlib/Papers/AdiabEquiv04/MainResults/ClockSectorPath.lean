/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockSectorBasis
public import Qatlib.Papers.AdiabEquiv04.MainResults.EarlyClockGap

@[expose] public section

/-!
# The path restricted to a computational input sector

In [AharonovEtAl2007Adiabatic], Claim 3.13, printed p. 16, the propagation
part agrees on every input sector with the clock-only path. The only
additional term in each sector is its time-zero input penalty.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.SpectralGap

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The embedding whose columns are the clock history for one fixed input word. -/
def sectorEmbed {n L : ℕ} (gates : GateSeq n) (x : CompBasis n) :
    Matrix (TotalBasis n L) (Fin (L + 1)) ℂ :=
  fun p t => sectorHist gates x t p

/-- The source clock path in an input sector, including its time-zero energy. -/
def sectorPath (L : ℕ) (s : ℝ) (wt : ℕ) : Hamiltonian (Fin (L + 1)) :=
  (HS0 L s).add (sectorInput L wt)

/-- A propagation block couples adjacent times within every input history. -/
theorem source_prop_on_sector {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (x : CompBasis n) (l : Fin L) (t : Fin (L + 1)) :
    (sourceProp hL (gateMatrix (gates l)) l).mat *ᵥ sectorHist gates x t =
      if t = l.castSucc then sectorHist gates x l.castSucc - sectorHist gates x l.succ
      else if t = l.succ then sectorHist gates x l.succ - sectorHist gates x l.castSucc
      else 0 := by
  let U := gateMatrix (gates l)
  have hf : U *ᵥ (prefixU gates l *ᵥ basisKet x) = prefixU gates (l.val + 1) *ᵥ basisKet x := by
    rw [prefix_succ, mulVec_mulVec]
  have hr : Uᴴ *ᵥ (prefixU gates (l.val + 1) *ᵥ basisKet x) = prefixU gates l *ᵥ basisKet x := by
    have h := (Matrix.mem_unitaryGroup_iff').mp (gate_matrix_unitary (gates l))
    rw [Matrix.star_eq_conjTranspose] at h
    change Uᴴ * U = 1 at h
    rw [← hf, mulVec_mulVec, h, Matrix.one_mulVec]
  change (sourceProp hL U l).mat *ᵥ clockTagged (legalClock L t)
    (prefixU gates t *ᵥ basisKet x) = _
  rw [source_prop_on_legal_clock]
  by_cases hp : t = l.castSucc
  · rw [ite_eq_left hp, ite_eq_left hp, hp]
    exact congrArg (fun v => sectorHist gates x l.castSucc - clockTagged (legalClock L l.succ) v) hf
  · rw [ite_eq_right hp, ite_eq_right hp]
    by_cases hq : t = l.succ
    · rw [ite_eq_left hq, ite_eq_left hq, hq]
      exact congrArg (fun v => sectorHist gates x l.succ - clockTagged (legalClock L l.castSucc) v) hr
    · rw [ite_eq_right hq, ite_eq_right hq]

/-- A physical diagonal action on the sector columns gives coordinatewise diagonal action. -/
private theorem sector_mul_diagonal {n L : ℕ} (gates : GateSeq n) (x : CompBasis n)
    (A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ) (d : Fin (L + 1) → ℂ)
    (h : ∀ t, A *ᵥ sectorHist gates x t = d t • sectorHist gates x t) :
    A * sectorEmbed (L := L) gates x = sectorEmbed (L := L) gates x * diagonal d := by
  ext p t
  rw [Matrix.mul_diagonal]
  have ht := congrFun (h t) p
  change (A * sectorEmbed (L := L) gates x) p t = d t * sectorEmbed (L := L) gates x p t at ht
  rw [ht, mul_comm]

/-- The clock penalty annihilates every column of a legal input sector. -/
private theorem clock_zero_sector {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (x : CompBasis n) :
    Hclock n L hL * sectorEmbed (L := L) gates x = 0 := by
  ext p t
  have h := clock_penalty_annihilates_legal hL (fun q => sectorChange gates q (x, t))
  have he : legalClockEmbed n L *ᵥ (fun q => sectorChange gates q (x, t)) =
      sectorHist gates x t := by
    funext y
    exact (congrFun (congrFun (sector_basis_eq gates) y) (x, t)).symm
  rw [he] at h
  exact congrFun h p

/-- The physical input penalty acts as the weight-dependent matrix in p. 16. -/
private theorem input_sector_mul {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (x : CompBasis n) :
    Hinput n L hL * sectorEmbed (L := L) gates x = sectorEmbed (L := L) gates x * (sectorInput L (inputWt x)).mat := by
  change Hinput n L hL * sectorEmbed (L := L) gates x = sectorEmbed (L := L) gates x *
    diagonal (fun t => if t = 0 then (inputWt x : ℂ) else 0)
  apply sector_mul_diagonal
  intro t
  simpa only [sectorInput, diagonal_apply_eq] using sector_input_eq hL gates x t

/-- The initial-clock projection acts as the initial reduced clock matrix on every sector. -/
private theorem init_clock_sector {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (x : CompBasis n) :
    Hclockinit n L hL * sectorEmbed (L := L) gates x = sectorEmbed (L := L) gates x * S0Init L := by
  rw [S0Init_eq_diagonal]
  apply sector_mul_diagonal
  intro t
  funext p
  change (basisProj (fun y : TotalBasis n L => y.2 ⟨0, by omega⟩ = 1) *ᵥ
    sectorHist gates x t) p = _
  rw [basisProj_mulVec]
  by_cases hp : p.2 = legalClock L t
  · by_cases ht : t.val = 0
    · simp [Pi.smul_apply, hp, legalClock, ht]
    · simp [Pi.smul_apply, hp, legalClock, ht, Nat.pos_of_ne_zero ht]
  · have hv : sectorHist gates x t p = 0 := by simp [sectorHist, clockTagged, hp]
    simp [Pi.smul_apply, hv]

/-- The contribution of one clock edge to the reduced propagation matrix. -/
private def sectorEdge {L : ℕ} (l : Fin L) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  fun j t => star (clockDiff L l j) * clockDiff L l t

/-- The physical propagation edge agrees with the reduced edge Gram matrix on every sector. -/
private theorem prop_sector_mul {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (x : CompBasis n) (l : Fin L) :
    (sourceProp hL (gateMatrix (gates l)) l).mat * sectorEmbed (L := L) gates x =
      sectorEmbed (L := L) gates x * sectorEdge l := by
  ext p t
  have ha := congrFun (source_prop_on_sector hL gates x l t) p
  change ((sourceProp hL (gateMatrix (gates l)) l).mat * sectorEmbed (L := L) gates x) p t = _ at ha
  rw [ha, Matrix.mul_apply]
  change _ = ∑ j, sectorHist gates x j p * (star (clockDiff L l j) * clockDiff L l t)
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have hsum : (∑ j, sectorHist gates x j p * star (clockDiff L l j)) =
      sectorHist gates x l.castSucc p - sectorHist gates x l.succ p := by
    simp [clockDiff, star_sub, apply_ite star, mul_sub, Finset.sum_sub_distrib, mul_ite]
  rw [hsum]
  have hne : l.castSucc ≠ l.succ := by
    intro h
    have he := congrArg Fin.val h
    simp at he
  by_cases hp : t = l.castSucc
  · simp [hp, clockDiff, hne.symm]
  · by_cases hq : t = l.succ
    · subst t
      rw [ite_eq_right hne.symm, ite_eq_left rfl]
      simp only [Pi.sub_apply, clockDiff, ite_eq_right hne, ite_true, zero_sub, mul_neg, mul_one]
      ring
    · simp [hp, hq, clockDiff, Ne.symm hp, Ne.symm hq]

/-- Initial endpoint restricted to one input sector. -/
private theorem init_sector_mul {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (x : CompBasis n) :
    (Hinit n L hL).mat * sectorEmbed (L := L) gates x =
      sectorEmbed (L := L) gates x * (S0Init L + (sectorInput L (inputWt x)).mat) := by
  change (Hclockinit n L hL + Hinput n L hL + Hclock n L hL) * sectorEmbed (L := L) gates x = _
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, init_clock_sector hL,
    input_sector_mul hL, clock_zero_sector hL, add_zero]

/-- Final endpoint restricted to one input sector. -/
private theorem final_sector_mul {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (x : CompBasis n) :
    (sourceFinal n L hL gates).mat * sectorEmbed (L := L) gates x =
      sectorEmbed (L := L) gates x * (S0Final L + (sectorInput L (inputWt x)).mat) := by
  have hsum : (∑ l : Fin L, sectorEdge l) = (clockDiff L)ᴴ * clockDiff L := by
    ext i j
    simp [sectorEdge, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change ((1 / 2 : ℂ) • (∑ l : Fin L, (sourceProp hL (gateMatrix (gates l)) l).mat) +
    Hinput n L hL + Hclock n L hL) * sectorEmbed (L := L) gates x = _
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, input_sector_mul hL, clock_zero_sector hL,
    add_zero, Matrix.sum_mul]
  simp_rw [prop_sector_mul hL gates]
  rw [← Matrix.mul_sum, hsum, final_eq_gram L (by omega), Matrix.mul_add, Matrix.mul_smul]

/-- Claim 3.13 on the actual path. Every input sector is invariant and carries the
same reduced clock path plus the diagonal Hamming-weight penalty. -/
theorem source_path_sector_mul {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (x : CompBasis n) (s : ℝ) :
    (sourcePath n L hL gates s).mat * sectorEmbed (L := L) gates x =
      sectorEmbed (L := L) gates x * (sectorPath L s (inputWt x)).mat := by
  let C := sectorEmbed (L := L) gates x
  let D := (sectorInput L (inputWt x)).mat
  let a : ℂ := ((1 - s : ℝ) : ℂ)
  let b : ℂ := (s : ℂ)
  change (a • (Hinit n L hL).mat + b • (sourceFinal n L hL gates).mat) * C =
    C * (a • S0Init L + b • S0Final L + D)
  have hInit : (Hinit n L hL).mat * C = C * (S0Init L + D) := init_sector_mul hL gates x
  have hFinal : (sourceFinal n L hL gates).mat * C = C * (S0Final L + D) :=
    final_sector_mul hL gates x
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hInit, hFinal]
  change a • (C * (S0Init L + D)) + b • (C * (S0Final L + D)) =
    C * (a • S0Init L + b • S0Final L + D)
  simp only [Matrix.mul_add, Matrix.mul_smul, smul_add]
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← Complex.ofReal_add]
    simp
  rw [add_add_add_comm, ← add_smul, hab, one_smul]

end Qatlib.Papers.AdiabEquiv04.MainResults
