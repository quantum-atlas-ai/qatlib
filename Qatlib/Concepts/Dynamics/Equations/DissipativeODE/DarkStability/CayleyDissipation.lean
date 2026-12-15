/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Equations.DissipativeODE.DarkStability.DarkSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Cayley energy and spectral bounds

For a given inverse of the Cayley denominator, the discrete orbit defines an
energy and a summed loss form. Comparison of these forms gives one-sided or
two-sided bounds on the real part of the generator spectrum.
-/

public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Concepts.DissipativeODE.DarkStability

open Matrix
open scoped BigOperators ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The resolvent Cayley step built from a two-sided inverse of its denominator. -/
@[expose] def cayleyStep (A R : Matrix ι ι ℂ) (h : ℝ) : Matrix ι ι ℂ :=
  (1 + (h : ℂ) • A) * R

/-- The finite Cayley metric, including the identity at index zero. -/
@[expose] def cayleyEnergy (T : Matrix ι ι ℂ) (p : ℕ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range p, (T ^ k)ᴴ * T ^ k

/-- The finite loss form of the same Cayley orbit, with the inverse factors
already canceled in the continuous Lyapunov identity. -/
@[expose] def cayleyLoss (T L : Matrix ι ι ℂ) (p : ℕ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range p, (T ^ k)ᴴ * L * T ^ k

/-- A nonempty Cayley metric is positive definite even when the loss is singular. -/
theorem cayleyEnergy_posDef (T : Matrix ι ι ℂ) (p : ℕ) :
    (cayleyEnergy T (p + 1)).PosDef := by
  induction p with
  | zero => simpa [cayleyEnergy] using (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef)
  | succ p ih =>
    have hp := Matrix.posSemidef_conjTranspose_mul_self (T ^ (p + 1))
    simpa only [cayleyEnergy, Nat.succ_eq_add_one, Finset.sum_range_succ] using ih.add_posSemidef hp

/-- The Cayley step commutes with the generator when the denominator has a two-sided inverse. -/
private theorem cayley_commute (A R : Matrix ι ι ℂ) (h : ℝ)
    (hAR : (1 - (h : ℂ) • A) * R = 1) (hRA : R * (1 - (h : ℂ) • A) = 1) :
    Commute A (cayleyStep A R h) := by
  let D := 1 - (h : ℂ) • A
  have hd : Commute A D := (Commute.one_right A).sub_right ((Commute.refl A).smul_right (h : ℂ))
  have hir : D * R = 1 := hAR
  have hil : R * D = 1 := hRA
  have hr : Commute A R := by
    change A * R = R * A
    calc
      A * R = (R * D) * A * R := by rw [hil, one_mul]
      _ = R * (D * A) * R := by rw [mul_assoc R D A]
      _ = R * (A * D) * R := by rw [hd.eq]
      _ = R * A * (D * R) := by simp only [mul_assoc]
      _ = R * A := by rw [hir, mul_one]
  exact ((Commute.one_right A).add_right ((Commute.refl A).smul_right (h : ℂ))).mul_right hr

/-- Summing the energy over a commuting trajectory transports the generator identity. -/
private theorem energy_identity_of_commute (A L T : Matrix ι ι ℂ)
    (ha : Aᴴ + A = (-2 : ℂ) • L) (hcomm : Commute A T) (p : ℕ) :
    Aᴴ * cayleyEnergy T p + cayleyEnergy T p * A = (-2 : ℂ) • cayleyLoss T L p := by
  simp only [cayleyEnergy, cayleyLoss, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hw := (hcomm.pow_right k).eq
  have hstar : (T ^ k)ᴴ * Aᴴ = Aᴴ * (T ^ k)ᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hw
  calc
    Aᴴ * ((T ^ k)ᴴ * T ^ k) + (T ^ k)ᴴ * T ^ k * A =
        (Aᴴ * (T ^ k)ᴴ) * T ^ k + (T ^ k)ᴴ * (T ^ k * A) := by simp only [mul_assoc]
    _ = ((T ^ k)ᴴ * Aᴴ) * T ^ k + (T ^ k)ᴴ * (A * T ^ k) := by rw [← hstar, hw]
    _ = (T ^ k)ᴴ * (Aᴴ + A) * T ^ k := by
      simp only [mul_add, add_mul, mul_assoc]
    _ = (-2 : ℂ) • ((T ^ k)ᴴ * L * T ^ k) := by
      rw [ha, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- The Hermitian part of a dissipative generator is determined by its loss. -/
private theorem generator_adjoint_sum (H L : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hL : L.IsHermitian) :
    (Complex.I • H - L)ᴴ + (Complex.I • H - L) = (-2 : ℂ) • L := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hH.eq, hL.eq]
  simp only [Complex.star_def, Complex.conj_I, neg_smul]
  rw [two_smul]
  abel

/-- The true dissipative generator has an exact continuous Lyapunov loss
on its finite Cayley metric, using the same loss matrix and no diagonalization. -/
theorem cayley_energy_identity (H L R : Matrix ι ι ℂ) (h : ℝ) (p : ℕ)
    (hH : H.IsHermitian) (hL : L.IsHermitian)
    (hl : (1 - (h : ℂ) • (Complex.I • H - L)) * R = 1)
    (hr : R * (1 - (h : ℂ) • (Complex.I • H - L)) = 1) :
    let A := Complex.I • H - L
    let T := cayleyStep A R h
    Aᴴ * cayleyEnergy T p + cayleyEnergy T p * A = (-2 : ℂ) • cayleyLoss T L p :=
  energy_identity_of_commute _ _ _ (generator_adjoint_sum H L hH hL)
    (cayley_commute _ _ h hl hr) p

omit [DecidableEq ι] in
/-- Testing the weighted energy on an eigenvector gives the real-part bound. -/
private theorem eigenvalue_re_le_of_weighted_loss (A P Q : Matrix ι ι ℂ)
    (hId : Aᴴ * P + P * A = (-2 : ℂ) • Q)
    (hp : P.PosDef) (c : ℝ) (hbound : (Q - (c : ℂ) • P).PosSemidef)
    (z : ℂ) (v : ι → ℂ) (hv : v ≠ 0) (hz : A *ᵥ v = z • v) :
    z.re ≤ -c := by
  let q := star v ⬝ᵥ (P *ᵥ v)
  have hpos : 0 < q.re := (RCLike.pos_iff.mp (hp.dotProduct_mulVec_pos hv)).1
  have hfirst : star v ⬝ᵥ ((Aᴴ * P) *ᵥ v) = star z * q := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star, hz, star_smul, smul_dotProduct, smul_eq_mul]
  have hsecond : star v ⬝ᵥ ((P * A) *ᵥ v) = z * q := by
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h := congrArg (fun M : Matrix ι ι ℂ => star v ⬝ᵥ (M *ᵥ v)) hId
  simp only [Matrix.add_mulVec, dotProduct_add, hfirst, hsecond,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← add_mul] at h
  have hreal := congrArg Complex.re h
  simp [Complex.mul_re, Complex.add_re, Complex.add_im] at hreal
  have hnon : 0 ≤ (star v ⬝ᵥ (Q - (c : ℂ) • P) *ᵥ v).re :=
    hbound.re_dotProduct_nonneg v
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hnon
  have hmul : (z.re + c) * q.re ≤ 0 := by
    dsimp only [q] at hreal ⊢
    nlinarith
  have hsign := nonpos_of_mul_nonpos_left hmul hpos
  linarith

/-- A positive metric and an exact weighted-loss identity bound the spectral
abscissa of the same generator under a positive semidefinite loss comparison. -/
theorem spectrum_re_le_of_weighted_loss (A P Q : Matrix ι ι ℂ)
    (hId : Aᴴ * P + P * A = (-2 : ℂ) • Q)
    (hp : P.PosDef) (c : ℝ) (hbound : (Q - (c : ℂ) • P).PosSemidef) :
    ∀ z ∈ spectrum ℂ A, z.re ≤ -c := by
  intro z hz
  have hz' : z ∈ spectrum ℂ A.toLin' := by
    simpa only [Matrix.spectrum_toLin'] using hz
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz').exists_hasEigenvector
  have heig : A *ᵥ v = z • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  exact eigenvalue_re_le_of_weighted_loss A P Q hId hp c hbound z v hv.2 heig

/-- A positive finite Cayley loss comparison bounds the spectral abscissa
of the actual generator. The number of observed iterates can be smaller
than the matrix dimension. -/
theorem cayley_spectrum_re_le (H L R : Matrix ι ι ℂ) (h c : ℝ) (p : ℕ)
    (hH : H.IsHermitian) (hL : L.IsHermitian)
    (hl : (1 - (h : ℂ) • (Complex.I • H - L)) * R = 1)
    (hr : R * (1 - (h : ℂ) • (Complex.I • H - L)) = 1)
    (hbound : let T := cayleyStep (Complex.I • H - L) R h
      (cayleyLoss T L (p + 1) - (c : ℂ) • cayleyEnergy T (p + 1)).PosSemidef) :
    ∀ z ∈ spectrum ℂ (Complex.I • H - L), z.re ≤ -c :=
  spectrum_re_le_of_weighted_loss _ _ _
    (cayley_energy_identity H L R h (p + 1) hH hL hl hr)
    (cayleyEnergy_posDef _ p) c hbound

/-- Reflecting the generator exchanges its loss form with the complementary one. -/
private theorem reflected_energy_identity (A P Q : Matrix ι ι ℂ) (ell : ℝ)
    (h : Aᴴ * P + P * A = (-2 : ℂ) • Q) :
    let reflected := (-(ell : ℂ)) • (1 : Matrix ι ι ℂ) - A
    reflectedᴴ * P + P * reflected = (-2 : ℂ) • ((ell : ℂ) • P - Q) := by
  have hs : star (-(ell : ℂ)) = -(ell : ℂ) := by simp
  dsimp only
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  calc
    ((-(ell : ℂ)) • P - Aᴴ * P) + ((-(ell : ℂ)) • P - P * A) =
        (-(ell : ℂ) + -(ell : ℂ)) • P - (Aᴴ * P + P * A) := by
      rw [add_smul]
      abel
    _ = (-2 : ℂ) • ((ell : ℂ) • P - Q) := by
      rw [h, smul_sub, smul_smul]
      have he : -(ell : ℂ) + -(ell : ℂ) = (-2 : ℂ) * (ell : ℂ) := by ring
      rw [he]

/-- Forward and complementary loss on the same Cayley trajectory certify
both edges of the real spectrum of the dissipative generator. -/
theorem cayley_spectrum_re_interval (H L R : Matrix ι ι ℂ) (h ell cPlus cMinus : ℝ) (p : ℕ)
    (hH : H.IsHermitian) (hL : L.IsHermitian)
    (hl : (1 - (h : ℂ) • (Complex.I • H - L)) * R = 1)
    (hr : R * (1 - (h : ℂ) • (Complex.I • H - L)) = 1)
    (hplus : let T := cayleyStep (Complex.I • H - L) R h
      (cayleyLoss T L (p + 1) - (cPlus : ℂ) • cayleyEnergy T (p + 1)).PosSemidef)
    (hminus : let T := cayleyStep (Complex.I • H - L) R h
      (((ell : ℂ) • cayleyEnergy T (p + 1) - cayleyLoss T L (p + 1)) -
        (cMinus : ℂ) • cayleyEnergy T (p + 1)).PosSemidef) :
    ∀ z ∈ spectrum ℂ (Complex.I • H - L), -ell + cMinus ≤ z.re ∧ z.re ≤ -cPlus := by
  intro z hz
  refine ⟨?_, cayley_spectrum_re_le H L R h cPlus p hH hL hl hr hplus z hz⟩
  let A := Complex.I • H - L
  let T := cayleyStep A R h
  let P := cayleyEnergy T (p + 1)
  let Q := cayleyLoss T L (p + 1)
  let reflected := (-(ell : ℂ)) • (1 : Matrix ι ι ℂ) - A
  have ha : z ∈ spectrum ℂ A.toLin' := by
    simpa only [Matrix.spectrum_toLin'] using hz
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr ha).exists_hasEigenvector
  have hvec : A *ᵥ v = z • v := by simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  have href : reflected *ᵥ v = (-(ell : ℂ) - z) • v := by
    simp only [reflected, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hvec, sub_smul]
  have hid : Aᴴ * P + P * A = (-2 : ℂ) • Q := cayley_energy_identity H L R h (p + 1) hH hL hl hr
  have bound := eigenvalue_re_le_of_weighted_loss reflected P ((ell : ℂ) • P - Q)
    (reflected_energy_identity A P Q ell hid) (cayleyEnergy_posDef T p)
    cMinus hminus (-(ell : ℂ) - z) v hv.2 href
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at bound
  linarith

end Qatlib.Concepts.DissipativeODE.DarkStability
