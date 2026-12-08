/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GaussSumEst02.RingEstimate.RamanujanSum
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Group.Pi.Units

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# CRT factorization of residue-ring Gauss sums

For pairwise coprime moduli, the global multiplicative character determines a local character
by restriction along the corresponding unit coordinate. The standard additive character
restricts with the inverse-cofactor twist. Together these give the full product identity
of [VanDamSeroussi2002], Fact 9, used in the first reduction of Theorem 2.
The factorization is an exact algebraic identity. It does not account for finding the
moduli or for the phase-estimation circuit on each factor.

[Source](https://arxiv.org/abs/quant-ph/0207131v1)
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Papers.GaussSumEst02.MainResults.Source
open Qatlib.Papers.GaussSumEst02.RingEstimate

noncomputable section

namespace Qatlib.Papers.GaussSumEst02.RingEstimate.CRTGaussProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) (hc : Pairwise fun i j => (m i).Coprime (m j))

/-- The product of the moduli outside coordinate `i`. -/
def crtCofactor (i : ι) : ℕ := ∏ j ∈ Finset.univ.erase i, m j

/-- The inverse of the cofactor in the local residue ring. -/
def crtTwist (i : ι) : ZMod (m i) := (crtCofactor m i : ZMod (m i))⁻¹

/-- The cofactor and the omitted modulus multiply to the full modulus. -/
theorem cofactor_mul_modulus (i : ι) : crtCofactor m i * m i = ∏ j, m j :=
  Finset.prod_erase_mul Finset.univ m (Finset.mem_univ i)

include hc in
/-- The cofactor is a unit because each remaining modulus is coprime to the local modulus. -/
theorem cofactor_isUnit (i : ι) : IsUnit (crtCofactor m i : ZMod (m i)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  apply Nat.Coprime.prod_left
  intro j hj
  exact hc (Finset.ne_of_mem_erase hj)

/-- Inverse CRT embeds the multiplicative coordinate as a unit when its entry is a unit. -/
private theorem unit_coordinate (i : ι) {a : ZMod (m i)} (ha : IsUnit a) :
    IsUnit ((ZMod.prodEquivPi m hc).symm (Pi.mulSingle i a)) := by
  apply IsUnit.map (ZMod.prodEquivPi m hc).symm.toMonoidHom
  apply Pi.isUnit_iff.mpr
  intro j
  by_cases h : j = i
  · subst j
    simpa using ha
  · simp [Pi.mulSingle_eq_of_ne h]

open scoped Classical in
/-- Restrict the global character to the local unit coordinate and extend by zero on
local nonunits. -/
def crtLocalChar (χ : DirichletChar (∏ j, m j)) (i : ι) : DirichletChar (m i) where
  toFun a := if IsUnit a then χ.toFun ((ZMod.prodEquivPi m hc).symm (Pi.mulSingle i a)) else 0
  map_one' := by simp [χ.map_one']
  map_zero_of_not_unit a ha := by simp [ha]
  map_mul_of_unit a b ha hb := by
    simp only [ha, hb, ha.mul hb, ite_true, Pi.mulSingle_mul, map_mul]
    exact χ.map_mul_of_unit _ _ (unit_coordinate m hc i ha) (unit_coordinate m hc i hb)
  norm_eq_one a ha := by
    simp only [ha, ite_true]
    exact χ.norm_eq_one _ (unit_coordinate m hc i ha)

/-- The zero-extended character is multiplicative on the whole residue ring. -/
private def dirichletHom {n : ℕ} (χ : DirichletChar n) : ZMod n →* ℂ where
  toFun := χ.toFun
  map_one' := χ.map_one'
  map_mul' x y := by
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · exact χ.map_mul_of_unit x y hx hy
      · rw [χ.map_zero_of_not_unit y hy, mul_zero]
        exact χ.map_zero_of_not_unit _ (fun h => hy (isUnit_of_mul_isUnit_right h))
    · rw [χ.map_zero_of_not_unit x hx, zero_mul]
      exact χ.map_zero_of_not_unit _ (fun h => hx (isUnit_of_mul_isUnit_left h))

/-- At each residue, the global character equals the product of the constructed local
characters, including the nonunit case. -/
theorem dirichlet_crt_value (χ : DirichletChar (∏ j, m j)) (x : ZMod (∏ j, m j)) :
    χ.toFun x = ∏ i, (crtLocalChar m hc χ i).toFun ((ZMod.prodEquivPi m hc) x i) := by
  classical
  let E := ZMod.prodEquivPi m hc
  by_cases hx : IsUnit x
  · have hunit := Pi.isUnit_iff.mp (hx.map E.toMonoidHom)
    have hprod : (∏ i, E.symm (Pi.mulSingle i (E x i))) = x := by
      apply E.injective
      rw [map_prod]
      funext i
      simp only [RingEquiv.apply_symm_apply, Finset.prod_apply]
      exact Fintype.prod_pi_mulSingle i (E x)
    calc
      χ.toFun x = (dirichletHom χ) (∏ i, E.symm (Pi.mulSingle i (E x i))) := by rw [hprod]; rfl
      _ = ∏ i, (dirichletHom χ) (E.symm (Pi.mulSingle i (E x i))) := map_prod _ _ _
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        change χ.toFun (E.symm (Pi.mulSingle i (E x i))) =
          if IsUnit (E x i) then χ.toFun (E.symm (Pi.mulSingle i (E x i))) else 0
        split_ifs with hi
        · rfl
        · exact (hi (hunit i)).elim
  · have hnot : ¬ ∀ i, IsUnit (E x i) := fun h =>
      hx (by simpa [E] using (Pi.isUnit_iff.mpr h).map E.symm.toMonoidHom)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    rw [χ.map_zero_of_not_unit x hx]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (crtLocalChar m hc χ i).map_zero_of_not_unit _ hi

variable [∀ i, NeZero (m i)] [NeZero (∏ i, m i)]

omit [NeZero (∏ i, m i)] in
/-- The additive coordinate is represented globally by its twisted local representative
times the cofactor. -/
private theorem crt_add_coordinate (i : ι) (a : ZMod (m i)) :
    (ZMod.prodEquivPi m hc).symm (Pi.single i a) =
      ((crtCofactor m i * (crtTwist m i * a).val : ℕ) : ZMod (∏ j, m j)) := by
  apply (ZMod.prodEquivPi m hc).injective
  rw [RingEquiv.apply_symm_apply]
  funext j
  rw [ZMod.prodEquivPi_apply, map_natCast, Nat.cast_mul]
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same, ZMod.natCast_zmod_val, crtTwist, ← mul_assoc,
      ZMod.mul_inv_of_unit _ (cofactor_isUnit m hc i), one_mul]
  · have hz : (crtCofactor m i : ZMod (m j)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr
        (Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
    rw [Pi.single_eq_of_ne hj, hz, zero_mul]

/-- The standard additive character on an embedded coordinate has the inverse-cofactor
frequency twist of Fact 9. -/
theorem std_addChar_crt_coordinate (i : ι) (a : ZMod (m i)) :
    ZMod.stdAddChar ((ZMod.prodEquivPi m hc).symm (Pi.single i a)) =
      ZMod.stdAddChar (crtTwist m i * a) := by
  rw [crt_add_coordinate m hc]
  let k := (crtTwist m i * a).val
  have hd : crtCofactor m i ≠ 0 := by
    intro hz
    exact (NeZero.ne (∏ j, m j)) (by rw [← cofactor_mul_modulus m i, hz, zero_mul])
  have hdc : (crtCofactor m i : ℂ) ≠ 0 := by exact_mod_cast hd
  have hmc : (m i : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (m i)
  calc
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((crtCofactor m i * k : ℕ) : ℂ) /
        ((∏ j, m j : ℕ) : ℂ)) := by
      simpa only [Int.cast_natCast] using
        (ZMod.stdAddChar_coe (N := ∏ j, m j) ((crtCofactor m i * k : ℕ) : ℤ))
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (m i : ℂ)) := by
      congr 1
      rw [← cofactor_mul_modulus m i]
      push_cast
      field_simp
    _ = _ := by
      simpa only [Int.cast_natCast, k, ZMod.natCast_zmod_val] using
        (ZMod.stdAddChar_coe (N := m i) (k : ℤ)).symm

/-- The ambient additive character splits along the CRT coordinates with the source's
frequency multipliers. -/
theorem std_addChar_crt_value (x : ZMod (∏ j, m j)) :
    ZMod.stdAddChar x =
      ∏ i, ZMod.stdAddChar (crtTwist m i * (ZMod.prodEquivPi m hc) x i) := by
  let E := ZMod.prodEquivPi m hc
  have hs : (∑ i, E.symm (Pi.single i (E x i))) = x := by
    apply E.injective
    rw [map_sum]
    funext i
    simp only [RingEquiv.apply_symm_apply, Finset.sum_apply]
    exact Fintype.sum_pi_single i (E x)
  have hadd (s : Finset ι) :
      ZMod.stdAddChar (∑ i ∈ s, E.symm (Pi.single i (E x i))) =
        ∏ i ∈ s, ZMod.stdAddChar (E.symm (Pi.single i (E x i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  calc
    _ = ∏ i, ZMod.stdAddChar (E.symm (Pi.single i (E x i))) := (congrArg ZMod.stdAddChar hs).symm.trans (hadd Finset.univ)
    _ = _ := Finset.prod_congr rfl (fun i _ => std_addChar_crt_coordinate m hc i (E x i))

/-- Fact 9 for any finite family of pairwise coprime moduli. The local characters come from
the given global character. Each frequency is the local reduction of the global frequency
times the inverse of the corresponding cofactor. -/
theorem ring_gauss_sum_crt (hm : ∀ i, 1 < m i) (hN : 1 < ∏ j, m j)
    (χ : DirichletChar (∏ j, m j)) (β : ZMod (∏ j, m j)) :
    ringGaussSum χ (zmodAddChar _ hN) β =
      ∏ i, ringGaussSum (crtLocalChar m hc χ i) (zmodAddChar _ (hm i))
        ((ZMod.prodEquivPi m hc) β i * crtTwist m i) := by
  classical
  let E := ZMod.prodEquivPi m hc
  let f := fun i (a : ZMod (m i)) =>
    (crtLocalChar m hc χ i).toFun a * ZMod.stdAddChar ((E β i * crtTwist m i) * a)
  change (∑ x, χ.toFun x * ZMod.stdAddChar (β * x)) = ∏ i, ∑ a, f i a
  calc
    _ = ∑ x, ∏ i, f i (E x i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [dirichlet_crt_value m hc, std_addChar_crt_value m hc, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [f, E, map_mul, Pi.mul_apply]
      congr 2
      ring
    _ = ∑ a : (∀ i, ZMod (m i)), ∏ i, f i (a i) :=
      Fintype.sum_equiv E.toEquiv _ _ (fun _ => rfl)
    _ = _ := by rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The global Gauss sum vanishes exactly when one of the local factors vanishes. -/
theorem ring_gauss_sum_crt_eq_zero_iff (hm : ∀ i, 1 < m i) (hN : 1 < ∏ j, m j)
    (χ : DirichletChar (∏ j, m j)) (β : ZMod (∏ j, m j)) :
    ringGaussSum χ (zmodAddChar _ hN) β = 0 ↔ ∃ i,
      ringGaussSum (crtLocalChar m hc χ i) (zmodAddChar _ (hm i))
        ((ZMod.prodEquivPi m hc) β i * crtTwist m i) = 0 := by
  rw [ring_gauss_sum_crt m hc hm hN]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]

end Qatlib.Papers.GaussSumEst02.RingEstimate.CRTGaussProduct
