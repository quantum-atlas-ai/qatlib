/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLegalPath
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockRepair

@[expose] public section

/-!
# The geometric clock penalty on the legal span and its complement

The three repaired corner projectors preserve the legal clock
shapes. For [AharonovEtAl2007Adiabatic], Lemmas 4.6–4.7,
the resulting penalty is zero on the physical gamma span and
is bounded below by one on its orthogonal complement.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Projection onto legal computational coordinates reads the corresponding physical amplitudes. -/
theorem geometry_legal_adjoint_apply {n R : ℕ} (hn : 0 < n)
    (v : Vector (Basis n R)) (a : HistoryCoord n R) :
    ((legalEmbed (R := R) hn)ᴴ *ᵥ v) a = v (legalWord (R := R) hn a) := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (legalWord (R := R) hn a)]
  · simp [Matrix.conjTranspose_apply, legalEmbed]
  · intro w _ hw
    simp [Matrix.conjTranspose_apply, legalEmbed, hw]
  · simp

/-- Orthogonality to the gamma span is equivalent to zero amplitude on all legal physical words. -/
theorem geometry_gamma_orthogonal_iff {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (v : Vector (Basis n R)) :
    (gammaEmbed hn C)ᴴ *ᵥ v = 0 ↔ ∀ w : Basis n R, LegalShape (shapeOf w) → v w = 0 := by
  classical
  let G := gammaCoords C
  have hG : Gᴴ * G = 1 := by
    simpa only [G, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (gamma_coords_unitary C)
  have hGr : G * Gᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (HistoryCoord n R))).mp hG
  rw [gamma_embed_eq, Matrix.conjTranspose_mul, ← mulVec_mulVec]
  change Gᴴ *ᵥ ((legalEmbed (R := R) hn)ᴴ *ᵥ v) = 0 ↔ _
  constructor
  · intro hv w hw
    have hz := congrArg (fun x => G *ᵥ x) hv
    rw [mulVec_mulVec, hGr, Matrix.one_mulVec, mulVec_zero] at hz
    obtain ⟨a, ha⟩ := (legalWordEquiv hn).surjective ⟨w, hw⟩
    have he : legalWord (R := R) hn a = w := congrArg Subtype.val ha
    rw [← he]
    exact (geometry_legal_adjoint_apply hn v a).symm.trans (congrFun hz a)
  · intro hv
    have hz : (legalEmbed (R := R) hn)ᴴ *ᵥ v = 0 := by
      funext a
      rw [geometry_legal_adjoint_apply]
      exact hv _ (legalWordEquiv hn a).prop
    rw [hz, mulVec_zero]

/-- The repaired clock penalty annihilates every vector supported on legal physical words. -/
theorem geometry_clock_zero_mulVec {n R : ℕ} (hn : 0 < n) (v : Vector (Basis n R))
    (hv : ∀ w : Basis n R, ¬ LegalShape (shapeOf w) → v w = 0) :
    (repairedClockHamiltonian (R := R) hn).mat *ᵥ v = 0 := by
  classical
  change (∑ r : ClockConstraint n R, basisProj (fun w => RejectsConstraint hn r (shapeOf w))) *ᵥ v = _
  rw [finset_sum_mulVec]
  apply Finset.sum_eq_zero
  intro r _
  rw [basisProj_mulVec]
  funext w
  by_cases hw : LegalShape (shapeOf w)
  · have hno := (legal_iff_no_constraint hn (shapeOf w)).mp hw r
    simp [hno]
  · simp [hv w hw]

/-- The repaired clock penalty annihilates every vector in the physical gamma span. -/
theorem geometry_gamma_clock_zero {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (v : Vector (HistoryCoord n R)) :
    (repairedClockHamiltonian (R := R) hn).mat *ᵥ (gammaEmbed hn C *ᵥ v) = 0 := by
  apply geometry_clock_zero_mulVec
  intro w hw
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro a _
  have hs : shapeOf w ≠ clockShape a.1 := by
    intro he
    apply hw
    rw [he]
    exact clock_shape_legal hn a.1
  change geometryGamma hn C a.1 a.2 w * v a = 0
  rw [geometry_gamma_sector hn C a.1 a.2 w hs, zero_mul]

/-- The clock penalty is at least the squared norm on the gamma orthogonal complement. -/
theorem geometry_gamma_clock_complement {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (v : Vector (Basis n R)) (hv : (gammaEmbed hn C)ᴴ *ᵥ v = 0) :
    normSq v ≤ rayleigh (repairedClockHamiltonian (R := R) hn).mat v :=
  repaired_clock_complement_bound hn v ((geometry_gamma_orthogonal_iff hn C v).mp hv)

/-- The actual penalized lattice path uses the repaired local clock tests with weight J. -/
def geometryPath {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (J s : ℝ) :
    Hamiltonian (Basis n R) :=
  (geometryBasePath h C s).add
    ((repairedClockHamiltonian (Nat.lt_of_lt_of_le (by decide : 0 < 2) h)).realSmul J)

/-- The clock penalty disappears exactly in the physical legal gamma compression. -/
theorem geometry_path_restrict {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (J s : ℝ) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    (restrict (gammaEmbed hn C) (geometryPath h C J s) (gamma_embed_isometry hn C)).mat =
      (geometryLegalPath h C s).mat := by
  intro hn
  let E := gammaEmbed hn C
  let K := (repairedClockHamiltonian (R := R) hn).mat
  have hz : K * E = 0 := by
    ext w a
    have hs := geometry_gamma_clock_zero hn C (basisKet a)
    have hE : E *ᵥ basisKet a = fun w' => E w' a := by
      funext w'
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
      · simp [basisKet]
      · intro b _ hb
        simp [basisKet, hb]
      · simp
    rw [hE] at hs
    exact congrFun hs w
  change Eᴴ * ((geometryBasePath h C s).mat + (J : ℂ) • K) * E =
    Eᴴ * (geometryBasePath h C s).mat * E
  rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, hz, smul_zero, add_zero, ← Matrix.mul_assoc]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
