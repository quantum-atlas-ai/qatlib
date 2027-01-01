/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bilinear propagation of commutator row budgets
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


variable {I : Type} [Fintype I] {F : I → Operator D}
variable {X Y : Operator D} {C B : ℝ}

/-- A uniform commutator row bound for two generating directions
extends to two real combinations with the product of their
respective absolute coefficient budgets. -/
theorem rows_commutator (h : ∀ i j, Row H (ad (F i) (F j)) B)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : Row F X C) (hy : Row F Y C) :
    Row H (ad X Y) (C*(C*B)) := by
  obtain ⟨v,rfl,hv⟩ := hx
  obtain ⟨w,rfl,hw⟩ := hy
  rw [decode_apply,decode_apply,Coupled.left_sum]
  simp only [ad_scale]
  simp only [map_sum,map_smul]
  exact rows_sum (fun i => rows_sum (h i) hB hw) (mul_nonneg hC hB) hv

/-- A scaled copy of each ordered pair inside H makes the
unscaled operators individually representable at reciprocal cost. -/
theorem unscale (hC : 0 < C) (hx : ∃ i, H i = C • X) : Row H X C⁻¹ := by
  obtain ⟨i,hi⟩ := hx
  have h := (unit_row H i).smul C⁻¹
  rwa [hi,inv_smul_smul₀ hC.ne',mul_one,abs_of_pos (inv_pos.mpr hC)] at h

/-- A signed symplectic entry multiplies the row norm by at
most one. -/
theorem by_entry {M : ℕ} (h : Row H X B) (hB : 0 ≤ B) (a b : Axis M) :
    Row H (omega a b • X) B :=
  (h.smul _).mono (mul_le_of_le_one_left hB (omega_bound a b))

variable {M : ℕ} {x p : Fin M → Operator D}

/-- A monomial bracket has a row of absolute sum at most 4/C
on the scaled pair family. This includes all coincident indices. -/
theorem pair_row (h : Canonical x p) (hC : 0 < C)
    (hs : ∀ a b, ∃ i, H i = C • quadratic x p a b)
    (a b c d : Axis M) :
    Row H (ad (quadratic x p a b) (quadratic x p c d)) (4*C⁻¹) := by
  have single (i j a b : Axis M) := by_entry (unscale hC (hs a b)) (by positivity) i j
  rw [quadratic_bracket h]
  refine ((((single b c a d).add (single a c b d)).add (single b d c a)).add
    (single a d c b)).mono ?_
  exact le_of_eq (by ring)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
