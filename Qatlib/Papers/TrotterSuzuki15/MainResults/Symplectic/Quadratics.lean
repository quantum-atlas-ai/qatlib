/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Brackets
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Synthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All homogeneous real quadratics form a finite Lie family
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}

/-- Real scaling of a skew operator preserves its pairing. -/
theorem real_skew {X : Operator D} (h : Skew X) (c : ℝ) : Skew (c • X) := by
  intro u v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,← Complex.coe_smul c,
    ← Complex.coe_smul c,inner_smul_left,inner_smul_right,Complex.conj_ofReal,h,mul_neg]

/-- A finite skew family with commutators in its real span defines
a Lie algebra, including when directions are linearly dependent. -/
theorem family_of_span {J : Type} [Fintype J] {H : J → Operator D}
    (hs : ∀ i, Skew (H i)) (hc : ∀ i j, ad (H i) (H j) ∈ hull H) :
    Family (hull H) := by
  refine ⟨Submodule.fg_span (Set.finite_range _),?_,?_⟩
  · intro X hx
    obtain ⟨v,rfl⟩ := represented hx
    exact skew_sum Finset.univ _ (fun i _ => real_skew (hs i) (v i))
  intro X hx Y hy
  refine bracket_span ?_ hx hy
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact hc i j

/-- All homogeneous symmetrically ordered real quadratics, in
skew-generator normalization. No restriction on coefficients or
definiteness is imposed. -/
def quadratics (x p : Fin M → Operator D) : Submodule ℝ (Operator D) :=
  hull (fun u : Pair M => quadratic x p u.1 u.2)

/-- Membership of every specified coordinate pair. -/
theorem quadratic_mem (x p : Fin M → Operator D) (a b : Axis M) :
    quadratic x p a b ∈ quadratics x p :=
  hull_mem (fun u : Pair M => quadratic x p u.1 u.2) (a,b)

/-- The commutator of any two coordinate pairs stays inside
the real span of the quadratic operators. -/
theorem bracket_mem (h : Canonical x p) (a b c d : Axis M) :
    ad (quadratic x p a b) (quadratic x p c d) ∈ quadratics x p := by
  let V := quadratics x p
  rw [quadratic_bracket h]
  exact V.add_mem (V.add_mem (V.add_mem (V.smul_mem _ (quadratic_mem x p a d))
    (V.smul_mem _ (quadratic_mem x p b d))) (V.smul_mem _ (quadratic_mem x p c a)))
    (V.smul_mem _ (quadratic_mem x p c b))

/-- Finite skew Lie closure on any invariant CCR domain. -/
theorem quadratic_family (h : Canonical x p) : Family (quadratics x p) :=
  family_of_span (H := fun u : Pair M => quadratic x p u.1 u.2)
    (fun u => quadratic_skew h u.1 u.2)
    (fun u v => bracket_mem h u.1 u.2 v.1 v.2)

/-- Each original position or momentum square, in its physical
normalization, belongs to this Lie algebra. -/
theorem square_mem (x p : Fin M → Operator D) (a : Axis M) :
    square (observable x p a) ∈ quadratics x p := by
  have hm := (quadratics x p).smul_mem (2:ℝ)⁻¹ (quadratic_mem x p a a)
  rwa [diagonal,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hm

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
