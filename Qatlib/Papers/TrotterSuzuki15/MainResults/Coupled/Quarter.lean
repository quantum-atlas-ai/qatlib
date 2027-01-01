/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact rotation of the collective observable with three diagonal shears
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


/-- The skew linear observable of the unnormalized coordinate sum. -/
def moment (x : Fin M → Operator D) := Complex.I • (∑ i, x i)

/-- A sum of symmetric first moments still gives a skew observable
after multiplication by i. -/
theorem moment_skew (h : ∀ i, Skew (Complex.I • x i)) : Skew (moment x) := by
  rw [moment,Finset.smul_sum]
  exact skew_sum _ _ fun i _ => h i

/-- A diagonal shear fixes the sum of its own first moments. -/
theorem moment_fixed (h : ∀ i j, ad (x i) (x j) = 0) :
    ad (diagonalPart x) (moment x) = 0 := by
  rw [moment,right_scalar,map_sum]
  simp only [diagonal_fixed h,Finset.sum_const_zero,smul_zero]

/-- Position shears send the summed momentum to the summed position. -/
theorem Canonical.moment_xp (h : Canonical x p) :
    ad (diagonalPart x) (moment p) = moment x := by
  rw [moment,moment,right_scalar,map_sum]
  simp only [h.diagonal_xp]

/-- A momentum shear has the opposite infinitesimal action. -/
theorem Canonical.moment_px (h : Canonical x p) :
    ad (diagonalPart p) (moment x) = -moment p := by
  rw [moment,moment,right_scalar,map_sum]
  simp only [h.diagonal_px,Finset.sum_neg_distrib,smul_neg]

/-- A simultaneous quarter rotation written as three diagonal
shears. Each shear will be charged once per physical mode. -/
def quarter (g f : Flow D) := g.act 1 * (f.act 1 * g.act 1)

/-- On the common domain this exact three-shear transformation
sends the position observable to minus the momentum observable. -/
theorem Canonical.rotate (h : Canonical x p) {g f : Flow D}
    (hg : g.gen = diagonalPart x) (hf : f.gen = diagonalPart p) (v : D) :
    quarter g f (moment x v) = -moment p (quarter g f v) := by
  have h₁ : conjugate g 1 (moment x) = moment x :=
    fixed (moment_skew h.position) (by rw [hg,moment_fixed h.xx]) _
  have h₂ : conjugate g 1 (moment p) = moment p + moment x := by
    rw [affine (moment_skew h.momentum) (by rw [hg,h.moment_xp,moment_fixed h.xx]),
      hg,h.moment_xp,one_smul]
  have h₃ : conjugate f 1 (moment x) = moment x + -moment p := by
    rw [affine (moment_skew h.position) (by rw [hf,h.moment_px,map_neg,moment_fixed h.pp,neg_zero]),
      hf,h.moment_px,one_smul]
  have h₄ : conjugate g 1 (conjugate f 1 (moment x)) = -moment p := by
    rw [h₃,map_add,map_neg,h₁,h₂]
    abel
  simp only [quarter,LinearIsometryEquiv.coe_mul,Function.comp_apply]
  rw [carry g 1 (moment x),h₁,carry f,carry g 1 (conjugate f 1 (moment x)),h₄,
    LinearMap.neg_apply]

/-- The same change of frame intertwines the two collective
quadratic generators. The factors of i and M are kept explicit. -/
theorem Canonical.rotate_square (h : Canonical x p) {g f : Flow D}
    (hg : g.gen = diagonalPart x) (hf : f.gen = diagonalPart p) (v : D) :
    quarter g f (collective x v) = collective p (quarter g f v) := by
  let F := quarter g f
  have ht (w : D) : F ((∑ i, x i) w) = -(∑ i, p i) (F w) := by
    have he := h.rotate hg hf w
    simp only [moment,LinearMap.smul_apply,map_smul,← smul_neg] at he
    exact smul_right_injective D Complex.I_ne_zero he
  change F (collective x v) = collective p (F v)
  simp only [collective,square,LinearMap.smul_apply,Module.End.mul_apply,← Complex.coe_smul,
    map_smul,ht,map_neg,neg_neg]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
