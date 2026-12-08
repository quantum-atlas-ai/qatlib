/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.AdiabaticDefs
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockRules
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLocalNorm
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometrySitePartition

@[expose] public section

/-!
# Small local matrix terms for the two-dimensional Hamiltonian

[AharonovEtAl2007Adiabatic], Definition 2.1 and Theorem 4.1,
use a matrix on one site or an oriented nearest-neighbor pair
with spectator identity. The local dimensions are six and
thirty-six, independently of the number of lattice sites.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The orientation of a lattice edge used to enumerate the local terms. -/
def GeometryEdge {n R : ℕ} (a b : Site n R) : Prop :=
  HorizontalNeighbor a b ∨ VerticalNeighbor a b

/-- Nearest-neighbor edges use two distinct sites. -/
theorem geometry_edge_ne {n R : ℕ} {a b : Site n R} (h : GeometryEdge a b) : a ≠ b := by
  intro he
  subst b
  rcases h with h | h
  · have he := h.2
    omega
  · have he := h.2
    omega

/-- A term gives its exact local matrix on one lattice site or a nearest-neighbor pair. -/
inductive LatticeTerm (n R : ℕ)
  | site (a : Site n R) (A : Matrix Particle Particle ℂ)
  | edge (a b : Site n R) (h : GeometryEdge a b) (A : Matrix (Particle × Particle) (Particle × Particle) ℂ)

/-- Evaluate a local matrix against the identity on the rest of the lattice. -/
def LatticeTerm.full {n R : ℕ} : LatticeTerm n R → Matrix (Basis n R) (Basis n R) ℂ
  | .site a A => partitionLift (singleSitePartition a) A
  | .edge a b h A => partitionLift (pairSitePartition a b (geometry_edge_ne h)) A

/-- The one-site local entry is multiplied by equality of all spectator sites. -/
theorem lattice_site_entry {n R : ℕ} (a : Site n R) (A : Matrix Particle Particle ℂ)
    (x y : Basis n R) :
    (LatticeTerm.site a A).full x y = if ∀ p, p ≠ a → x p = y p then A (x a) (y a) else 0 := by
  classical
  change partitionLift (singleSitePartition a) A x y = _
  rw [local_lift_entry]
  exact ite_congr (propext (single_spectator_iff a x y)) (fun _ => rfl) (fun _ => rfl)

/-- The two-site local entry is multiplied by equality of all spectator sites. -/
theorem lattice_edge_entry {n R : ℕ} (a b : Site n R) (h : GeometryEdge a b)
    (A : Matrix (Particle × Particle) (Particle × Particle) ℂ) (x y : Basis n R) :
    (LatticeTerm.edge a b h A).full x y =
      if ∀ p, p ≠ a → p ≠ b → x p = y p then A (x a, x b) (y a, y b) else 0 := by
  classical
  change partitionLift (pairSitePartition a b (geometry_edge_ne h)) A x y = _
  rw [local_lift_entry]
  exact ite_congr (propext (pair_spectator_iff a b (geometry_edge_ne h) x y)) (fun _ => rfl) (fun _ => rfl)

/-- A diagonal projection on one particle lifts to the same physical test. -/
theorem lattice_projector_site {n R : ℕ} (a : Site n R) (test : Particle → Prop) :
    letI := Classical.propDecidable
    (LatticeTerm.site a (basisProj test)).full = basisProj (fun w => test (w a)) := by
  classical
  ext x y
  rw [lattice_site_entry]
  simp only [basisProj, ← ite_and]
  have h :
      ((∀ p : Site n R, p ≠ a → x p = y p) ∧ (x a = y a ∧ test (x a))) ↔
        x = y ∧ test (x a) := by
    constructor
    · rintro ⟨hs, ha, ht⟩
      refine ⟨?_, ht⟩
      funext p
      by_cases he : p = a
      · simpa only [he] using ha
      · exact hs p he
    · rintro ⟨h, ht⟩
      subst y
      simp [ht]
  by_cases hp : x = y ∧ test (x a)
  · rw [ite_eq_left (h.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (fun hv => hp (h.mp hv)), ite_eq_right hp]

/-- A diagonal projection on a neighboring pair lifts to the same physical test. -/
theorem lattice_projector_edge {n R : ℕ} (a b : Site n R) (e : GeometryEdge a b)
    (test : Particle × Particle → Prop) :
    letI := Classical.propDecidable
    (LatticeTerm.edge a b e (basisProj test)).full = basisProj (fun w => test (w a, w b)) := by
  classical
  ext x y
  rw [lattice_edge_entry]
  simp only [basisProj, ← ite_and]
  have h :
      ((∀ p : Site n R, p ≠ a → p ≠ b → x p = y p) ∧ ((x a, x b) = (y a, y b) ∧ test (x a, x b))) ↔
        x = y ∧ test (x a, x b) := by
    constructor
    · rintro ⟨hs, hab, ht⟩
      refine ⟨?_, ht⟩
      funext p
      by_cases ha : p = a
      · simpa only [ha] using congrArg Prod.fst hab
      · by_cases hb : p = b
        · simpa only [hb] using congrArg Prod.snd hab
        · exact hs p ha hb
    · rintro ⟨h, ht⟩
      subst y
      simp [ht]
  by_cases hp : x = y ∧ test (x a, x b)
  · rw [ite_eq_left (h.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (fun hv => hp (h.mp hv)), ite_eq_right hp]

/-- The adjoint of a stencil acts on the same support with its adjoint local matrix. -/
def LatticeTerm.adjoint {n R : ℕ} : LatticeTerm n R → LatticeTerm n R
  | .site a A => .site a Aᴴ
  | .edge a b h A => .edge a b h Aᴴ

/-- Lifting a stencil commutes with its adjoint. -/
theorem lattice_adjoint_full {n R : ℕ} (t : LatticeTerm n R) :
    t.adjoint.full = t.fullᴴ := by
  classical
  cases t with
  | site a A =>
    ext x y
    simp only [LatticeTerm.adjoint, Matrix.conjTranspose_apply, lattice_site_entry]
    have he : (∀ p : Site n R, p ≠ a → x p = y p) ↔ (∀ p : Site n R, p ≠ a → y p = x p) :=
      ⟨fun h p hp => (h p hp).symm, fun h p hp => (h p hp).symm⟩
    by_cases hx : ∀ p : Site n R, p ≠ a → x p = y p
    · rw [ite_eq_left hx, ite_eq_left (he.mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (he.mpr h)), star_zero]
  | edge a b e A =>
    ext x y
    simp only [LatticeTerm.adjoint, Matrix.conjTranspose_apply, lattice_edge_entry]
    have he : (∀ p : Site n R, p ≠ a → p ≠ b → x p = y p) ↔
        (∀ p : Site n R, p ≠ a → p ≠ b → y p = x p) :=
      ⟨fun h p hp hq => (h p hp hq).symm, fun h p hp hq => (h p hp hq).symm⟩
    by_cases hx : ∀ p : Site n R, p ≠ a → p ≠ b → x p = y p
    · rw [ite_eq_left hx, ite_eq_left (he.mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (he.mpr h)), star_zero]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
