/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.FormClosure
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dual norm estimates for weak physical observables
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {p x' : Hilbert 1}
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- Dual criterion for a weak image, in squared norm form. -/
theorem weak_image {A : Operator (Wave 1)} (hC : 0 ≤ C)
    (h : ∀ f : Wave 1, ‖inner ℂ z (inclusion 1 (A f))‖^2 ≤ C*‖inclusion 1 f‖^2) :
    ∃ w : Hilbert 1, Weak A z w ∧ ‖w‖^2 ≤ C := by
  have hh (f : Wave 1) : ‖inner ℂ z (inclusion 1 (A f))‖ ≤ Real.sqrt C*‖inclusion 1 f‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt hC]
    exact h f
  let F := (innerSL ℂ z).toLinearMap.comp ((inclusion 1).comp A)
  let G := F.extendOfNorm (inclusion 1)
  let w := (InnerProductSpace.toDual ℂ (Hilbert 1)).symm G
  have hw : Weak A z w := by
    intro f
    rw [show inner ℂ w (inclusion 1 f) = G (inclusion 1 f) from InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq (f := F) (Coupled.Schrodinger.dense 1) ⟨_,hh⟩ f
  have hb : ‖w‖ ≤ Real.sqrt C := by
    refine norm_from_dense (Coupled.Schrodinger.dense 1) (by positivity) fun f => ?_
    rw [hw]
    exact hh f
  exact ⟨w,hw,(pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hC)⟩

/-- Symmetry and Cauchy-Schwarz on a weak observable graph. -/
theorem Weak.bound {A : Operator (Wave 1)} (h : Weak A z w) (hc : ‖w‖^2 ≤ C)
    (g : Wave 1) : ‖inner ℂ z (inclusion 1 (A g))‖^2 ≤ C*‖inclusion 1 g‖^2 := by
  rw [← h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- Closed inequalities on the joint smooth graph transfer to
the full weak domain. -/
theorem Form.transfer (h : Form d z p x') (F : Hilbert 1 → Hilbert 1 → Hilbert 1 → Prop)
    (hc : IsClosed {a : Triple | F (a 0) (a 1) (a 2)})
    (hs : ∀ f : Wave 1, F (inclusion 1 f) (inclusion 1 (P₁ f)) (inclusion 1 ((X₁^d) f))) :
    F z p x' := by
  have he := (form_iff (a := triple z p x') (d := d)).mp h
  refine closure_minimal ?_ hc he
  rintro _ ⟨f,rfl⟩
  exact hs f

/-- Position has a physical L² image for every state in the
weak form domain of a positive even potential. -/
theorem Form.position_image (h : Form d z p x') (hd : 0 < d) :
    ∃ v : Hilbert 1, Weak X₁ z v ∧ ‖v‖^2 ≤ ‖z‖^2 + ‖x'‖^2 := by
  refine weak_image (by positivity) fun g => ?_
  apply h.transfer (fun z _ x => ‖inner ℂ z (inclusion 1 (X₁ g))‖^2 ≤
    (‖z‖^2 + ‖x‖^2)*‖inclusion 1 g‖^2)
  · exact isClosed_le (((component 0).inner continuous_const).norm.pow 2)
      ((((component 0).norm.pow 2).add ((component 2).norm.pow 2)).mul continuous_const)
  intro f
  have hx := (form_smooth 1 f).2
  rw [pow_one] at hx
  exact hx.bound (position_bound hd f) g

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
