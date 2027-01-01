/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
public import Qatlib.Papers.QImagTime19.MainResults.FilterIdentity

@[expose] public section

/-!
# Physical support of a local Trotter term and its filter

The exponential and the filter effect are supported on the original
sites of the term. Enlarging that set to its neighborhood is used to
commute a test on the exterior past the filter. The correlation estimate
will still use the smaller original support.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalFilter

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale

universe u
variable {ι E D : Type u} [Fintype ι] [Fintype E] [Fintype D]
  [DecidableEq ι] [DecidableEq E] [DecidableEq D]

/-- Insertion of a local operator is a unital real algebra homomorphism. -/
def insertion (e : ι ≃ E × D) : Matrix D D ℂ →ₐ[ℝ] Matrix ι ι ℂ :=
  AlgHom.ofLinearMap
    { toFun := lift e
      map_add' := by
        intro X Y
        ext i j
        simp only [lift, Matrix.of_apply, Matrix.add_apply]
        split <;> simp
      map_smul' := by
        intro c X
        ext i j
        simp only [lift, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
        split <;> simp }
    (lift_one e) (fun X Y => (lift_mul e X Y).symm)

/-- Filtering by the embedded Hamiltonian acts in the indicated domain. -/
theorem filter_lift (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ) :
    filterOp (lift e H) τ = lift e (filterOp H τ) := by
  let : NormedAlgebra ℚ (Matrix D D ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hl : Continuous (insertion e) :=
    (insertion e).toLinearMap.continuous_of_finiteDimensional
  have he := NormedSpace.map_exp (insertion e) hl ((-τ) • H)
  rw [map_smul] at he
  exact he.symm

/-- The effect used to test correlations has this same physical support. -/
theorem effect_lift (e : ι ≃ E × D) (H : Matrix D D ℂ) (τ : ℝ) :
    effect (lift e H) τ = lift e (effect H τ) := by
  rw [effect, effect, filter_lift, lift_adjoint, lift_mul]

variable {N : ℕ}

/-- The computational basis of the entire lattice register. -/
abbrev Bits (N : ℕ) := Fin N → Bool

/-- A single matrix on the indicated physical sites, tensored with
the identity on all other sites. -/
def Supported (S : Finset (Fin N)) (H : Matrix (Bits N) (Bits N) ℂ) : Prop :=
  ∃ A, H = lift (splitSites S) A

/-- The filter and effect never require more sites than the Hamiltonian
term they are computed from. -/
theorem supported_effect {S : Finset (Fin N)} {H : Matrix (Bits N) (Bits N) ℂ}
    (h : Supported S H) (τ : ℝ) :
    Supported S (filterOp H τ) ∧ Supported S (effect H τ) := by
  obtain ⟨A,rfl⟩ := h
  exact ⟨⟨_,filter_lift _ _ _⟩,⟨_,effect_lift _ _ _⟩⟩

/-- A fixed support can be enlarged by inserting identity actions
on the additional physical wires. -/
theorem enlarge {S T : Finset (Fin N)} (hst : S ⊆ T)
    {H : Matrix (Bits N) (Bits N) ℂ} (hs : Supported S H) : Supported T H := by
  classical
  obtain ⟨A,rfl⟩ := hs
  let prior (x : T → Bool) (i : S) := x ⟨i.val,hst i.property⟩
  let rest (x : T → Bool) (i : {j : T // j.val ∉ S}) := x i.val
  let B := Matrix.of fun x y : T → Bool =>
    if rest x = rest y then A (prior x) (prior y) else 0
  refine ⟨B, ?_⟩
  ext x y
  rw [splitSites_apply S, splitSites_apply T]
  let xs (i : {j // j ∉ S}) := x i.val
  let ys (i : {j // j ∉ S}) := y i.val
  let xt (i : {j // j ∉ T}) := x i.val
  let yt (i : {j // j ∉ T}) := y i.val
  let xr : T → Bool := fun i => x i.val
  let yr : T → Bool := fun i => y i.val
  have he : xs = ys ↔ xt = yt ∧ rest xr = rest yr := by
    constructor
    · intro h
      exact ⟨funext fun j => congrFun h ⟨j.val,fun e => j.property (hst e)⟩,
        funext fun j => congrFun h ⟨j.val.val,j.property⟩⟩
    · rintro ⟨h,k⟩
      funext j
      by_cases ht : j.val ∈ T
      · exact congrFun k ⟨⟨j.val,ht⟩,j.property⟩
      · exact congrFun h ⟨j.val,ht⟩
  change (if xs = ys then A (prior xr) (prior yr) else 0) =
    if xt = yt then (if rest xr = rest yr then A (prior xr) (prior yr) else 0) else 0
  simp only [he, ite_and]

end Qatlib.Papers.QImagTime19.MainResults.LocalFilter
