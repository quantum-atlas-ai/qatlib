/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing a trial vector with the lowest real line

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical

namespace Line

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {A : Matrix V V ℝ} {E r : ℝ}

/-- A lower bound on all excited levels controls the missing mass in the
trial direction. This argument uses no lower bound on the lowest energy itself. -/
theorem residual (h : A.IsHermitian) (w : V → ℝ) (hw : w ⬝ᵥ w = 1)
    (he : E + 1/32 ≤ second h)
    (hr : (A *ᵥ w - E • w) ⬝ᵥ (A *ᵥ w - E • w) ≤ r^2) :
    1 - (w ⬝ᵥ ground h)^2 ≤ (32*r)^2 := by
  let v := A *ᵥ w - E • w
  have hl (i : V) : (w ⬝ᵥ mode h i)^2 ≤ 32^2 * (v ⬝ᵥ mode h i)^2 +
      if i = bottomIndex V then (w ⬝ᵥ ground h)^2 else 0 := by
    by_cases hi : i = bottomIndex V
    · subst i
      rw [ite_eq_left rfl]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right hi,add_zero,show v = A *ᵥ w - E • w from rfl,
      Crossing.component,mul_pow,← mul_assoc]
    have hk : 1/32 ≤ h.eigenvalues i - E := by linarith [second_le h i hi]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,mode_mass,mode_mass,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),hw] at hs
  unfold v at hs
  linarith

/-- An eigenvector at the bottom of a strictly gapped real matrix is a
scalar multiple of its ordered ground vector, including the zero case. -/
theorem collinear (h : A.IsHermitian) (hg : low h < second h) (u : V → ℝ)
    (hu : A *ᵥ u = low h • u) :
    u = (u ⬝ᵥ ground h) • ground h := by
  have hp := penalty h u
  rw [qform_of_eigenvector _ _ _ hu] at hp
  have hh : u ⬝ᵥ u ≤ (u ⬝ᵥ ground h)^2 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hg)
    linarith
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  apply le_antisymm _ (sq_mass _)
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,ground_unit,dotProduct_comm (ground h) u]
  linarith

/-- The same angle bound holds when projecting a ground vector onto the
trial direction, without choosing its sign. -/
theorem angle (h : A.IsHermitian) (hg : low h < second h)
    (w : V → ℝ) (hw : w ⬝ᵥ w = 1) (hm : 1 - (w ⬝ᵥ ground h)^2 ≤ r^2)
    (u : V → ℝ) (hu : A *ᵥ u = low h • u) :
    let y := u - (w ⬝ᵥ u) • w
    y ⬝ᵥ y ≤ r^2 * (u ⬝ᵥ u) := by
  dsimp only
  rw [collinear h hg u hu]
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,ground_unit,hw,dotProduct_comm (ground h) w]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (u ⬝ᵥ ground h))]

end Line

end Qatlib.Papers.AdiabPower02.MainResults.Physical
