/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Representation
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of existence, uniqueness and full products to standard L²
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Schrodinger
open UniformSpace (Completion)
open MeasureTheory
variable {M : ℕ}

/-- Express a complete-space gate in the usual L² model. -/
def realize (G : Gate (Completion (Wave M))) : Gate (Hilbert M) :=
  ((identify M).symm.trans G).trans (identify M)

/-- Express an L² gate on the completion of its dense smooth domain. -/
def retract (G : Gate (Hilbert M)) : Gate (Completion (Wave M)) :=
  ((identify M).trans G).trans (identify M).symm

/-- The two transports are mutually inverse. -/
theorem realize_retract (G : Gate (Hilbert M)) : realize (retract G) = G := by
  apply LinearIsometryEquiv.ext
  intro z
  simp only [realize,retract,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Transport of a list leaves the order, action and duration of
each individual factor unchanged. -/
theorem realize_product (w : List (Gate (Completion (Wave M)))) :
    product (w.map realize) = realize (product w) := by
  induction w with
  | nil =>
    apply LinearIsometryEquiv.ext
    intro z
    simp [product,realize]
  | cons G w ih =>
    rw [List.map_cons,product,product,ih]
    apply LinearIsometryEquiv.ext
    intro z
    simp only [realize,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

/-- The unitary group of an operator on the Schwartz domain,
specified by its strong derivative at the origin in ordinary L². -/
def Solves (X : Operator (Wave M)) (U : ℝ → Gate (Hilbert M)) :=
  (∀ z, U 0 z = z) ∧ (∀ t s z, U (t+s) z = U t (U s z)) ∧
  ∀ f : Wave M, HasDerivAt (fun t => U t (inclusion M f)) (inclusion M (X f)) 0

variable {X : Operator (Wave M)} {U : ℝ → Gate (Completion (Wave M))}
    {V : ℝ → Gate (Hilbert M)}

/-- A generated group on the domain completion has the required
Schwartz derivative in the standard physical Hilbert space. -/
theorem realize_group (h : Generated X U) : Solves X (fun t => realize (U t)) := by
  refine ⟨fun z => ?_,fun t s z => ?_,fun f => ?_⟩
  · simp only [realize,LinearIsometryEquiv.trans_apply,h.zero,
      LinearIsometryEquiv.apply_symm_apply]
  · simp only [realize,LinearIsometryEquiv.trans_apply,h.add,
      LinearIsometryEquiv.symm_apply_apply]
  let A := ((identify M).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  simp only [realize,LinearIsometryEquiv.trans_apply,← identify_coe,
    LinearIsometryEquiv.symm_apply_apply]
  exact A.hasFDerivAt.comp_hasDerivAt _ (h.origin f)

/-- The physical infinitesimal equation also pulls back. In
particular any realization on L² is covered by uniqueness. -/
theorem Solves.back (h : Solves X V) : Generated X (fun t => retract (V t)) where
  zero := by
    intro z
    simp only [retract,LinearIsometryEquiv.trans_apply,h.1,
      LinearIsometryEquiv.symm_apply_apply]
  add := by
    intro t s z
    simp only [retract,LinearIsometryEquiv.trans_apply,h.2.1,
      LinearIsometryEquiv.apply_symm_apply]
  origin := by
    intro f
    let A := ((identify M).symm.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
    have he : HasDerivAt (fun t => (identify M).symm (V t (inclusion M f)))
        ((identify M).symm (inclusion M (X f))) 0 :=
      A.hasFDerivAt.comp_hasDerivAt _ (h.2.2 f)
    rw [← identify_coe (X f),LinearIsometryEquiv.symm_apply_apply] at he
    simp only [retract,LinearIsometryEquiv.trans_apply,identify_coe]
    exact he

/-- The group is strongly continuous even on vectors outside
the smooth domain. -/
theorem Solves.continuous (h : Solves X V) (z : Hilbert M) :
    Continuous fun t => V t z := by
  have he := (identify M).continuous.comp (h.back.continuous ((identify M).symm z))
  simpa only [Function.comp_def,retract,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply] using he

/-- Uniqueness of the group on the completion implies uniqueness
on the ambient L² space with the literal Schwartz derivative. -/
theorem solves_unique (h : ∃! U, Generated X U) : ∃! V, Solves X V := by
  obtain ⟨U,hu,hunique⟩ := h
  refine ⟨fun t => realize (U t),realize_group hu,fun V hV => ?_⟩
  have he := hunique _ hV.back
  funext t
  rw [← he,realize_retract]

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
