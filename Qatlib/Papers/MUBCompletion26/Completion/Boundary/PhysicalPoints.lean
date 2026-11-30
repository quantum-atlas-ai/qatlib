/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MUBCompletion26.SchemeFinite.BoundaryIsolation.BoundaryEquations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Proposition 3.5: physical points of `Z_C`

Source: Hao-Yu Sun, *Mutually unbiased bases: common states, completion, and extension
obstructions*, fixed arXiv:2610.12180v1, Proposition 3.5, §3.4
(<https://arxiv.org/abs/2610.12180v1>).

Conjugation-fixed points of `Z_C` have nonzero `t`. The statements below
give the correspondence with common-unbiased rays of `I` and `C` on
representatives, using projective equivalence for the two coordinates.

## Main statements

* `sum_z_mul_eq_sum_v_mul`, `eq_zero_case`: the sum identity (3.2) and the omitted
  `j = 0` equation of (3.1).
* `fixed_norms`: at a conjugation-fixed point all coordinates of `z` and of `Cᴴ z`
  have the same squared modulus.
* `commonUnbiased_rescale`: a vector with constant moduli rescales to a common-unbiased ray.
* `exists_commonUnbiased_of_fixed`, `isConjFixed_of_commonUnbiased`: the two directions
  of the correspondence.
* `prop_3_5`: nonzero `t` and the two directions on representatives.

Concretely: a conjugation-fixed pair `w = λ • conj z` of `Z_C` has equal moduli
`|z i|² = |v j|² =: c` (with `v = Cᴴ z`), hence `t = λ c ≠ 0` and `q = z / √(6c)`
is a unit vector with `|q i|² = |(Cᴴ q) j|² = 1/6`.  Conversely every
common-unbiased ray `q` gives the fixed pair `(q, conj q)`.  The omitted `j = 0`
equation of (3.1) is recovered from the ten displayed equations by the identity
(3.2) `∑ i, z i * w i = ∑ j, v j * u j`, which uses `C Cᴴ = 1`.
-/

open Matrix
open scoped Matrix BigOperators

set_option autoImplicit false

namespace Qatlib.Papers.MUBCompletion26.Completion.Boundary

open Qatlib.Papers.MUBCompletion26.SchemeFinite.BoundaryIsolation

noncomputable section

/-! ## Elementary complex identities -/

/-- `z * conj z = ‖z‖²` as a complex number. -/
theorem mul_star_self (a : ℂ) : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `star (c • z) = conj c • star z` entrywise. -/
theorem starVec_smul (c : ℂ) (z : Vec) : starVec (c • z) = star c • starVec z := by
  ext i
  simp [starVec, smul_eq_mul]

/-- `Cᵀ *ᵥ conj z = conj (C* z)`. -/
theorem transpose_mulVec_starVec (C : Matrix (Fin 6) (Fin 6) ℂ) (z : Vec) :
    Cᵀ *ᵥ starVec z = starVec (Cᴴ *ᵥ z) := by
  ext j
  simp [Matrix.mulVec, dotProduct, starVec, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    star_sum, star_mul, mul_comm]

/-- Conjugation preserves projective equivalence. -/
theorem projRel_starVec {z z' : Vec} (h : projRel z z') :
    projRel (starVec z) (starVec z') := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨star c, star_ne_zero.mpr hc, starVec_smul c z⟩

/-! ## Equation (3.2): the sum identity -/

/-- Equation (3.2) of arXiv:2610.12180v1: for `C` unitary, the sum of the
`z_i w_i` equals the sum of the `v_j u_j`, with `v = C* z`, `u = Cᵀ w`. -/
theorem sum_z_mul_eq_sum_v_mul (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C)
    (z w : Vec) :
    (∑ i, z i * w i) = ∑ j, (Cᴴ *ᵥ z) j * (Cᵀ *ᵥ w) j := by
  have hCC : C * Cᴴ = 1 := mul_eq_one_comm.mp hflat.2
  have hkey : (Cᴴ)ᵀ * Cᵀ = (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    rw [← Matrix.transpose_mul, hCC, Matrix.transpose_one]
  show z ⬝ᵥ w = (Cᴴ *ᵥ z) ⬝ᵥ (Cᵀ *ᵥ w)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hkey, Matrix.vecMul_one]

/-- `(3.2)` consequence: if the ten equations of `Z_C` hold, then so does the
omitted equation `v_0 u_0 = t` (arXiv:2610.12180v1, (3.2), §3.1). -/
theorem eq_zero_case (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C)
    {z w : Vec} (hZ : ZEq C z w) :
    (Cᴴ *ᵥ z) 0 * (Cᵀ *ᵥ w) 0 = z 0 * w 0 := by
  classical
  set t : ℂ := z 0 * w 0 with ht
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun i => z i * w i) (Finset.mem_univ (0 : Fin 6))
  have hcard : (Finset.univ.erase (0 : Fin 6)).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_erase : Finset.sum (Finset.univ.erase (0 : Fin 6)) (fun i => z i * w i)
      = 5 * t := by
    have hconst : Finset.sum (Finset.univ.erase (0 : Fin 6)) (fun i => z i * w i)
        = Finset.sum (Finset.univ.erase (0 : Fin 6)) (fun _ => t) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hZ.1 i (Finset.ne_of_mem_erase hi)
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  have hsumz : (∑ i, z i * w i) = 6 * t := by
    rw [← hsplit, hsum_erase]
    show 5 * t + z 0 * w 0 = 6 * t
    rw [← ht]; ring
  have hsplitv := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun j => (Cᴴ *ᵥ z) j * (Cᵀ *ᵥ w) j) (Finset.mem_univ (0 : Fin 6))
  have hsum_erase_v : Finset.sum (Finset.univ.erase (0 : Fin 6))
      (fun j => (Cᴴ *ᵥ z) j * (Cᵀ *ᵥ w) j) = 5 * t := by
    have hconst : Finset.sum (Finset.univ.erase (0 : Fin 6))
        (fun j => (Cᴴ *ᵥ z) j * (Cᵀ *ᵥ w) j)
        = Finset.sum (Finset.univ.erase (0 : Fin 6)) (fun _ => t) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hZ.2 j (Finset.ne_of_mem_erase hj)
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  have hsumv : (∑ j, (Cᴴ *ᵥ z) j * (Cᵀ *ᵥ w) j)
      = (Cᴴ *ᵥ z) 0 * (Cᵀ *ᵥ w) 0 + 5 * t := by
    rw [← hsplitv, hsum_erase_v, add_comm]
  have h6 : (6 : ℂ) * t = (Cᴴ *ᵥ z) 0 * (Cᵀ *ᵥ w) 0 + 5 * t := by
    rw [← hsumz, sum_z_mul_eq_sum_v_mul C hflat z w]
    exact hsumv
  have h7 : (Cᴴ *ᵥ z) 0 * (Cᵀ *ᵥ w) 0 = (6 : ℂ) * t - 5 * t := by
    rw [h6]; ring
  have h8 : (6 : ℂ) * t - 5 * t = t := by ring
  rw [h7, h8, ht]

/-! ## Equal moduli at a fixed point -/

/-- At a conjugation-fixed point `w = λ · conj z` of `Z_C`, all six coordinates of
`z` and all six coordinates of `C* z` share the same modulus squared
(arXiv:2610.12180v1, proof of Proposition 3.5, §3.4). -/
theorem fixed_norms (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C)
    {z w : Vec} (hZ : ZEq C z w) {lam : ℂ} (hlam : lam ≠ 0)
    (hw : w = lam • starVec z) :
    (∀ i, ‖z i‖ ^ 2 = ‖z 0‖ ^ 2) ∧ (∀ j, ‖(Cᴴ *ᵥ z) j‖ ^ 2 = ‖z 0‖ ^ 2) := by
  classical
  -- All ten equations hold, and by (3.2) also the `j = 0` one.
  have hkey : ∀ j : Fin 6, (Cᴴ *ᵥ z) j * (Cᵀ *ᵥ w) j = z 0 * w 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact eq_zero_case C hflat hZ
    · exact hZ.2 j hj
  have hw0 : w 0 = lam * star (z 0) := by rw [hw]; rfl
  have huj : ∀ j, (Cᵀ *ᵥ w) j = lam * star ((Cᴴ *ᵥ z) j) := by
    intro j
    calc (Cᵀ *ᵥ w) j = (Cᵀ *ᵥ (lam • starVec z)) j := by rw [hw]
      _ = lam * (Cᵀ *ᵥ starVec z) j := by rw [Matrix.mulVec_smul]; rfl
      _ = lam * star ((Cᴴ *ᵥ z) j) := by rw [transpose_mulVec_starVec]; rfl
  constructor
  · intro i
    by_cases hi : i = 0
    · subst hi; rfl
    have h := hZ.1 i hi
    rw [hw] at h
    simp only [starVec, Pi.smul_apply, smul_eq_mul] at h
    have h' : lam * ((‖z i‖ ^ 2 : ℝ) : ℂ) = lam * ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
      calc lam * ((‖z i‖ ^ 2 : ℝ) : ℂ) = lam * (z i * star (z i)) := by rw [mul_star_self]
        _ = z i * (lam * star (z i)) := by ring
        _ = z 0 * (lam * star (z 0)) := h
        _ = lam * (z 0 * star (z 0)) := by ring
        _ = lam * ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by rw [mul_star_self]
    exact Complex.ofReal_injective (mul_left_cancel₀ hlam h')
  · intro j
    have hj := hkey j
    rw [huj j, hw0] at hj
    have h' : lam * ((‖(Cᴴ *ᵥ z) j‖ ^ 2 : ℝ) : ℂ) = lam * ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
      calc lam * ((‖(Cᴴ *ᵥ z) j‖ ^ 2 : ℝ) : ℂ)
          = lam * ((Cᴴ *ᵥ z) j * star ((Cᴴ *ᵥ z) j)) := by rw [mul_star_self]
        _ = (Cᴴ *ᵥ z) j * (lam * star ((Cᴴ *ᵥ z) j)) := by ring
        _ = z 0 * (lam * star (z 0)) := hj
        _ = lam * (z 0 * star (z 0)) := by ring
        _ = lam * ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by rw [mul_star_self]
    exact Complex.ofReal_injective (mul_left_cancel₀ hlam h')

/-! ## From a fixed point to a common-unbiased ray -/

/-- The scaling `q = z / √(6c)` (with `c = ‖z 0‖²`) is common-unbiased whenever
the moduli of `z` and `C* z` are constant. -/
theorem commonUnbiased_rescale (C : Matrix (Fin 6) (Fin 6) ℂ) {z : Vec} {c : ℝ}
    (hc : 0 < c) (hz : ∀ i, ‖z i‖ ^ 2 = c)
    (hv : ∀ j, ‖(Cᴴ *ᵥ z) j‖ ^ 2 = c) :
    ∃ q : Vec, CommonUnbiasedRay C q ∧ projRel z q := by
  classical
  set r : ℝ := Real.sqrt (6 * c) with hr_def
  have h6c : 0 < 6 * c := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr h6c
  have hr2 : r ^ 2 = 6 * c := Real.sq_sqrt h6c.le
  have hrn : r ≠ 0 := ne_of_gt hr
  set μ : ℂ := ((r⁻¹ : ℝ) : ℂ) with hμ_def
  have hμne : μ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (inv_pos.mpr hr))
  refine ⟨μ • z, ⟨?_, ?_⟩, ⟨μ, hμne, rfl⟩⟩
  · intro i
    have happ : (μ • z) i = μ * z i := rfl
    rw [happ]
    have hμnorm : ‖μ‖ = r⁻¹ := by
      rw [hμ_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hnorm : ‖μ * z i‖ = r⁻¹ * ‖z i‖ := by rw [norm_mul, hμnorm]
    rw [hnorm, mul_pow, hz i, inv_pow, hr2]
    field_simp
  · intro j
    have hmul : Cᴴ *ᵥ (μ • z) = μ • (Cᴴ *ᵥ z) := Matrix.mulVec_smul Cᴴ μ z
    rw [hmul]
    have happ : (μ • (Cᴴ *ᵥ z)) j = μ * (Cᴴ *ᵥ z) j := rfl
    rw [happ]
    have hμnorm : ‖μ‖ = r⁻¹ := by
      rw [hμ_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hnorm : ‖μ * (Cᴴ *ᵥ z) j‖ = r⁻¹ * ‖(Cᴴ *ᵥ z) j‖ := by rw [norm_mul, hμnorm]
    rw [hnorm, mul_pow, hv j, inv_pow, hr2]
    field_simp

/-- Proposition 3.5, forward direction: a conjugation-fixed point of `Z_C` yields
a common-unbiased ray (arXiv:2610.12180v1, §3.4). -/
theorem exists_commonUnbiased_of_fixed (C : Matrix (Fin 6) (Fin 6) ℂ)
    (hflat : FlatUnitary C) {z w : Vec} (h : IsConjFixed C z w) :
    ∃ q : Vec, CommonUnbiasedRay C q ∧ projRel q z ∧ projRel (starVec q) w := by
  classical
  obtain ⟨hzne, hZ, lam, hlam, hw⟩ := h
  obtain ⟨hnormz, hnormv⟩ := fixed_norms C hflat hZ hlam hw
  obtain ⟨i0, hi0⟩ : ∃ i0, z i0 ≠ 0 := by
    by_contra hc
    exact hzne (funext (by simpa using hc))
  have hcpos : 0 < ‖z 0‖ ^ 2 := by
    have hne : ‖z 0‖ ^ 2 ≠ 0 := by
      rw [← hnormz i0]
      have : ‖z i0‖ ≠ 0 := norm_ne_zero_iff.mpr hi0
      positivity
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
  obtain ⟨q, hcu, hzq⟩ := commonUnbiased_rescale C (z := z) (c := ‖z 0‖ ^ 2) hcpos hnormz hnormv
  refine ⟨q, hcu, projRel_symm hzq, ?_⟩
  have hstar : projRel (starVec q) (starVec z) := projRel_symm (projRel_starVec hzq)
  exact projRel_trans hstar ⟨lam, hlam, hw⟩

/-! ## From a common-unbiased ray to a fixed point -/

/-- Proposition 3.5, converse direction: the pair `(q, conj q)` of a
common-unbiased ray is conjugation fixed (arXiv:2610.12180v1, §3.4). -/
theorem isConjFixed_of_commonUnbiased (C : Matrix (Fin 6) (Fin 6) ℂ) {q : Vec}
    (h : CommonUnbiasedRay C q) : IsConjFixed C q (starVec q) := by
  classical
  have hqne : q ≠ 0 := by
    intro hq0
    have h0 := h.1 0
    rw [hq0] at h0
    simp at h0
  have hdiag : ∀ i, q i * star (q i) = (((1 : ℝ) / 6 : ℝ) : ℂ) := by
    intro i
    rw [mul_star_self, h.1 i]
  have hdiagv : ∀ j, (Cᴴ *ᵥ q) j * star ((Cᴴ *ᵥ q) j) = (((1 : ℝ) / 6 : ℝ) : ℂ) := by
    intro j
    rw [mul_star_self, h.2 j]
  refine ⟨hqne, ⟨?_, ?_⟩, 1, one_ne_zero, by simp⟩
  · intro i _
    show q i * star (q i) = q 0 * star (q 0)
    rw [hdiag i, hdiag 0]
  · intro j _
    show (Cᴴ *ᵥ q) j * (Cᵀ *ᵥ starVec q) j = q 0 * starVec q 0
    rw [transpose_mulVec_starVec]
    show (Cᴴ *ᵥ q) j * star ((Cᴴ *ᵥ q) j) = q 0 * star (q 0)
    rw [hdiagv j, hdiag 0]

/-! ## Proposition 3.5 -/

/-- Proposition 3.5 (arXiv:2610.12180v1, §3.4).  For a flat unitary `C`:

* every conjugation-fixed point of `Z_C` has `t = z_0 w_0 ≠ 0` (boundary type
  (3.3) has no fixed points);
* every conjugation-fixed point is, up to projective rescaling, of the form
  `(q, conj q)` for a common-unbiased ray `q` of `I` and `C`;
* conversely every common-unbiased ray gives a conjugation-fixed point `(q, conj q)`.

The first coordinate of the fixed pair determines the projective class
of `q`, and the second determines its conjugate class. -/
theorem prop_3_5 (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C) :
    (∀ z w : Vec, IsConjFixed C z w → z 0 * w 0 ≠ 0) ∧
    (∀ z w : Vec, IsConjFixed C z w →
        ∃ q : Vec, CommonUnbiasedRay C q ∧ projRel q z ∧ projRel (starVec q) w) ∧
    (∀ q : Vec, CommonUnbiasedRay C q → IsConjFixed C q (starVec q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z w h
    obtain ⟨hzne, hZ, lam, hlam, hw⟩ := h
    have hw0 : w 0 = lam * star (z 0) := by rw [hw]; rfl
    rw [hw0]
    have hz0 : z 0 ≠ 0 := by
      intro h0
      obtain ⟨i0, hi0⟩ : ∃ i0, z i0 ≠ 0 := by
        by_contra hc
        exact hzne (funext (by simpa using hc))
      have hn := (fixed_norms C hflat hZ hlam hw).1 i0
      have : ‖z i0‖ ^ 2 = 0 := by simpa [h0] using hn
      have hnorm0 : ‖z i0‖ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      exact hi0 (norm_eq_zero.mp hnorm0)
    exact mul_ne_zero hz0 (mul_ne_zero hlam (star_ne_zero.mpr hz0))
  · intro z w h
    exact exists_commonUnbiased_of_fixed C hflat h
  · intro q h
    exact isConjFixed_of_commonUnbiased C h

end

end Qatlib.Papers.MUBCompletion26.Completion.Boundary
