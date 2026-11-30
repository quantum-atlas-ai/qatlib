/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoncommGibbs23.MainResults.DetailedBalance
public import Qatlib.Papers.NoncommGibbs23.MainResults.DriftFixedPoint
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Gibbs discriminants in the Hilbert–Schmidt pairing

For [ChenKastoryanoGilyen2023], Proposition I.1 and Proposition E.3, the
discriminant is the similarity transform of a generator by sandwiching with
the fourth root of the reference state. We use explicit inverse fourth roots
and the trace Hilbert–Schmidt pairing on finite matrices. The results concern
the discriminant as a matrix superoperator. Spectral sign and circuit
implementations are outside their scope.
-/

set_option autoImplicit false

namespace Qatlib.Papers.NoncommGibbs23.MainResults

open Qatlib.Papers.NoncommGibbs23.MainResults Matrix

variable {D : ℕ}

/-- The quarter-power similarity `Γ_q⁻¹ ∘ L ∘ Γ_q`, with `q = ρ^{1/4}`. -/
noncomputable def gibbsDiscriminant (q qInv : Operator D) (L : SuperOp D) : SuperOp D :=
  fun X => gammaRho qInv (L (gammaRho q X))

/-- Sandwiching by a Hermitian matrix is self-adjoint for the trace pairing. -/
private theorem hs_pair_gamma (q : Operator D) (hq : qᴴ = q) (X Y : Operator D) :
    hsPair (gammaRho q X) Y = hsPair X (gammaRho q Y) := by
  simp only [hsPair, gammaRho, Matrix.conjTranspose_mul, hq]
  rw [show q * (Xᴴ * q) * Y = q * (Xᴴ * (q * Y)) by noncomm_ring,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Transporting an adjoint through the quarter-power similarity exchanges
the two sandwich factors. -/
private theorem hs_adjoint_discriminant {q qi : Operator D} {L Ldag : SuperOp D}
    (hq : qᴴ = q) (hi : qiᴴ = qi) (hL : IsHSAdjoint L Ldag) :
    IsHSAdjoint (gibbsDiscriminant q qi L) (gibbsDiscriminant qi q Ldag) := by
  intro X Y
  simp only [gibbsDiscriminant]
  rw [hs_pair_gamma qi hi, hL, hs_pair_gamma q hq]

/-- For an exactly detailed-balanced generator with zero adjoint on the
identity, the quarter-power discriminant is Hilbert–Schmidt self-adjoint and
annihilates the square root of the reference state. -/
theorem gibbs_discriminant_self_adjoint_and_annihilates
    {ρ r ri q qi : Operator D} {L Ldag : SuperOp D}
    (hq : qᴴ = q) (hi : qiᴴ = qi) (hqi : q * qi = 1) (hiq : qi * q = 1)
    (hqr : q * q = r) (hiri : qi * qi = ri)
    (hL : IsHSAdjoint L Ldag) (hdb : IsRhoDetailedBalanced ρ r ri L Ldag)
    (htrace : Ldag 1 = 0) :
    IsHSAdjoint (gibbsDiscriminant q qi L) (gibbsDiscriminant q qi L) ∧
      gibbsDiscriminant q qi L r = 0 := by
  have hind (X : Operator D) : gibbsDiscriminant qi q Ldag X = gibbsDiscriminant q qi L X := by
    have hl : q * ri = qi := by rw [← hiri, ← mul_assoc, hqi, one_mul]
    have hr : ri * q = qi := by rw [← hiri, mul_assoc, hiq, mul_one]
    have hleft : r * qi = q := by rw [← hqr, mul_assoc, hqi, mul_one]
    have hright : qi * r = q := by rw [← hqr, ← mul_assoc, hiq, one_mul]
    simp only [gibbsDiscriminant, hdb.2.2.2, gammaRho]
    rw [show r * (qi * X * qi) * r = (r * qi) * X * (qi * r) by noncomm_ring,
      hleft, hright]
    rw [show q * (ri * L (q * X * q) * ri) * q = (q * ri) * L (q * X * q) * (ri * q)
      by noncomm_ring, hl, hr]
  constructor
  · intro X Y
    rw [← hind Y]
    exact hs_adjoint_discriminant hq hi hL X Y
  · have hr : gammaRho q r = ρ := by
      rw [gammaRho, ← hqr, show q * (q * q) * q = (q * q) * (q * q) by noncomm_ring,
        hqr, hdb.2.2.1]
    simp only [gibbsDiscriminant, hr, propositionII1_fixedPoint hdb htrace]
    simp [gammaRho]

/-- Under detailed balance with unitary drift, the Hermitian and
anti-Hermitian parts of the quarter-power discriminant both annihilate `√ρ`.
The parts are formed using the genuine Hilbert–Schmidt adjoint obtained by
reversing the similarity on `L†`. -/
theorem drift_discriminant_parts_annihilate
    {ρ r ri q qi Q : Operator D} {L Ldag : SuperOp D}
    (hq : qᴴ = q) (hi : qiᴴ = qi) (hqi : q * qi = 1) (hiq : qi * q = 1)
    (hqr : q * q = r) (hL : IsHSAdjoint L Ldag)
    (hdb : IsRhoDetailedBalancedDrift ρ r ri Q L Ldag) (htrace : Ldag 1 = 0) :
    IsHSAdjoint (gibbsDiscriminant q qi L) (gibbsDiscriminant qi q Ldag) ∧
    (1 / 2 : ℂ) • (gibbsDiscriminant q qi L r + gibbsDiscriminant qi q Ldag r) = 0 ∧
    (1 / 2 : ℂ) • (gibbsDiscriminant q qi L r - gibbsDiscriminant qi q Ldag r) = 0 := by
  refine ⟨hs_adjoint_discriminant hq hi hL, ?_⟩
  have hr : gammaRho q r = ρ := by
    rw [gammaRho, ← hqr, show q * (q * q) * q = (q * q) * (q * q) by noncomm_ring,
      hqr, hdb.2.2.1]
  have hunit : gammaRho qi r = 1 := by
    rw [gammaRho, ← hqr, show qi * (q * q) * qi = (qi * q) * (q * qi) by noncomm_ring,
      hiq, hqi, one_mul]
  simp only [gibbsDiscriminant, hr, hunit, propositionE1_fixedPointDrift hdb htrace, htrace]
  simp [gammaRho]

end Qatlib.Papers.NoncommGibbs23.MainResults
