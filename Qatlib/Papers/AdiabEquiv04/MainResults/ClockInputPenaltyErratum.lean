/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Semidefinite input comparison on a nonzero-input clock sector

[AharonovEtAl2007Adiabatic], arXiv v2 printed p. 16, immediately
before Lemma 3.14, calls the difference between the input penalty
and M positive definite. Its diagonal entries at times 1 through L
are zero. The positive semidefinite comparison gives the ground-energy
lower bound needed in the proof of Lemma 3.12.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexOrder
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The input penalty on a history-clock sector with an input word of weight `wt`.
The paper's comparison matrix M is the case `wt = 1`. -/
def sectorInput (L wt : ℕ) : Hamiltonian (Fin (L + 1)) :=
  ⟨diagonal fun t => if t = 0 then (wt : ℂ) else 0,
    isHermitian_diagonal_of_self_adjoint _ (funext fun t => by
      by_cases ht : t = 0 <;> simp [ht])⟩

/-- The p. 16 input-sector difference is positive semidefinite, vanishes on
the normalized time-one coordinate, and suffices for ground-energy monotonicity. -/
theorem input_psd_fix {L wt : ℕ} (hL : 1 ≤ L) (hwt : 1 ≤ wt) :
    let A := sectorInput L wt
    let M := sectorInput L 1
    let D := A.mat - M.mat
    let t : Fin (L + 1) := ⟨1, by omega⟩
    D.PosSemidef ∧ ¬D.PosDef ∧ IsNormalized (basisKet t) ∧ D *ᵥ basisKet t = 0 ∧
      ∀ H : Hamiltonian (Fin (L + 1)),
        (∀ v, rayleigh (H.add M).mat v ≤ rayleigh (H.add A).mat v) ∧
        ∀ hc : 0 < Fintype.card (Fin (L + 1)),
          groundEnergy (H.add M) hc ≤ groundEnergy (H.add A) hc := by
  intro A M D t
  let d : Fin (L + 1) → ℂ := fun i => if i = 0 then (wt : ℂ) - 1 else 0
  have hdiag : D = diagonal d := by
    change diagonal (fun i => if i = 0 then (wt : ℂ) else 0) -
      diagonal (fun i => if i = 0 then ((1 : ℕ) : ℂ) else 0) = diagonal d
    rw [diagonal_sub]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [d, hi]
  have ht : t ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    change 1 = 0 at hh
    omega
  have hSemi : D.PosSemidef := by
    rw [hdiag, posSemidef_diagonal_iff]
    intro i
    by_cases hi : i = 0
    · have hreal : (1 : ℝ) ≤ (wt : ℝ) := by exact_mod_cast hwt
      simp only [d, ite_eq_left hi]
      apply RCLike.nonneg_iff.mpr
      change 0 ≤ ((wt : ℂ) - 1).re ∧ ((wt : ℂ) - 1).im = 0
      simpa using sub_nonneg.mpr hreal
    · simp [d, hi]
  have hDef : ¬D.PosDef := by
    rw [hdiag, posDef_diagonal_iff]
    intro hd
    simpa [d, ht] using hd t
  have hz : D *ᵥ basisKet t = 0 := by
    rw [hdiag]
    funext i
    rw [mulVec_diagonal]
    by_cases hi : i = t
    · subst i
      simp [d, ht]
    · simp [basisKet, hi]
  refine ⟨hSemi, hDef, normSq_basisKet t, hz, fun H => ?_⟩
  have hComparison (v : Vector (Fin (L + 1))) :
      rayleigh (H.add M).mat v ≤ rayleigh (H.add A).mat v := by
    have hNonneg : 0 ≤ rayleigh D v := hSemi.re_dotProduct_nonneg v
    have hSum := rayleigh_add M.mat D v
    have hMat : M.mat + D = A.mat := by dsimp only [D]; abel
    rw [hMat] at hSum
    change rayleigh (H.mat + M.mat) v ≤ rayleigh (H.mat + A.mat) v
    rw [rayleigh_add, rayleigh_add]
    linarith
  refine ⟨hComparison, fun hc => ?_⟩
  obtain ⟨v, hv⟩ := exists_groundVec (H.add A) hc
  exact (groundEnergy_le_rayleigh (H.add M) hc v hv.1).trans
    ((hComparison v).trans_eq (rayleigh_of_groundVector (H.add A) hc v hv))

end Qatlib.Papers.AdiabEquiv04.MainResults
