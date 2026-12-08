/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspColumnReduction
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspModularRows
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

/-!
# Equations for a source stabilizer basis

[Kitaev1995], Section 1, Equation (1), and Section 4. The decoded
rational coordinates of a generating family determine the source
lattice, which has an integer basis with the prescribed triangular
form. Its diagonal entries divide the modulus of the decoded
system. The theorem is an algebraic existence result.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Nonzero pivots in a triangular column family give independence
over the integer coefficient ring. -/
theorem asp_triangular_linear_independent {k : ℕ} (B : Fin k → AspLattice k)
    (hD : ∀ j, B j j ≠ 0) (hT : ∀ j i, j < i → B j i = 0) : LinearIndependent ℤ B := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let S := (Finset.univ : Finset (Fin k)).filter (fun j => c j ≠ 0)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := S.max' hS
  have hj : j ∈ S := Finset.max'_mem S hS
  have hjc : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hz := congrFun hc j
  change (∑ i : Fin k, c i • B i) j = 0 at hz
  simp only [Finset.sum_apply, Pi.smul_apply, Int.zsmul_eq_mul] at hz
  rw [Finset.sum_eq_single j] at hz
  · exact (mul_ne_zero hjc (hD j)) hz
  · intro t _ ht
    by_cases ht' : t < j
    · rw [hT t j ht', mul_zero]
    · have hji : j < t := lt_of_le_of_ne (le_of_not_gt ht') (Ne.symm ht)
      have htS : t ∉ S := fun hh => (not_le_of_gt hji) (Finset.le_max' S t hh)
      have hc₀ : c t = 0 := by
        by_contra ht₀
        exact htS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht₀⟩)
      rw [hc₀, zero_mul]
  · simp

/-- The modular system from a generating decoded family determines
a basis with precisely the bounds on entries in Equation (1). Its
positive pivots divide the modulus determined by the same samples. -/
theorem asp_source_bounded_basis {k m n : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (e : I ↪ Reg n) (χ : Fin m → AddChar (AspSourceQuotient k a) ℂ)
    (hgen : AddSubgroup.closure (Set.range χ) = ⊤) :
    let d := aspRowModulus (fun i j => aspSourceCharacterLabel a (χ i) j)
    ∃ B : Fin k → AspLattice k,
      LinearIndependent ℤ B ∧
      (∀ j, 0 < B j j ∧ B j j ∣ (d : ℤ) ∧ B j j ≤ (2^n : ℕ)) ∧
      (∀ j i, j < i → B j i = 0) ∧
      (∀ j i, i < j → 0 ≤ B j i ∧ B j i < B i i) ∧
      AddSubgroup.closure (Set.range B) = AddAction.stabilizer (AspLattice k) a := by
  let S := AddAction.stabilizer (AspLattice k) a
  let d := aspRowModulus (fun i j => aspSourceCharacterLabel a (χ i) j)
  obtain ⟨hd, hdle, _, _, hS⟩ := asp_source_modular_stabilizer a e χ hgen
  obtain ⟨T,hT,hbelow,_,hspan⟩ := asp_bounded_triangular_generators S hd hS
  let B := fun j : Fin k => aspReduceUpper T j.val (T j)
  obtain ⟨hdiag,hBbelow,habove,hBspan⟩ :=
    asp_normalized_triangular_generators T (fun j => (hT j).2.1) hbelow
  have hpos (j : Fin k) : 0 < B j j := by
    have he : B j j = T j j := hdiag j
    exact he.symm ▸ (hT j).2.1
  refine ⟨B, asp_triangular_linear_independent B (fun j => (hpos j).ne') hBbelow,
    ?_, hBbelow, habove, hBspan.trans hspan⟩
  intro j
  have hdiv : B j j ∣ (d : ℤ) := by
    have he : B j j = T j j := hdiag j
    exact he.symm ▸ (hT j).2.2
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hle : (d : ℤ) ≤ ((2^n : ℕ) : ℤ) := by exact_mod_cast hdle
  exact ⟨hpos j, hdiv, (Int.le_of_dvd hdZ hdiv).trans hle⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
