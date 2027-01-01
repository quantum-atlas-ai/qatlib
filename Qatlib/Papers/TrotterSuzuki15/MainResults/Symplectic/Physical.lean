/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Active
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.SpaceTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Arbitrary real quadratic Hamiltonians on standard L²
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

/-- The real space of all symmetrically ordered quadratic skew
generators in the usual M-mode Schrödinger representation. -/
def algebra (M : ℕ) := quadratics (position (M := M)) momentum

/-- The physical algebra satisfies the finite Lie and skew
hypotheses on the actual Schwartz domain. -/
theorem physical_family (M : ℕ) : Family (algebra M) := quadratic_family (canonical M)

/-- Every physical homogeneous real quadratic admits the strong
domain action. There is no stability or positivity assumption. -/
theorem physical_groups (M : ℕ) : Available {Y | Y ∈ algebra M} :=
  Symplectic.available (canonical M) (Schrodinger.available M)

/-- A pulse from the prescribed list, with the signed duration,
the strong generator on Schwartz space and its unique L² group. -/
def Allowed (xs : List (Operator (Wave M))) (G : Gate (Hilbert M)) :=
  ∃ A ∈ xs, ∃ s : ℝ, ∃! U,
    Solves A U ∧ (∀ f, Continuous fun t => U t f) ∧ G = U s

/-- A word that implements the sum on all of L² using only the
original list of directions. -/
def Solution (xs : List (Operator (Wave M))) (t : ℝ) (w : List (Gate (Hilbert M))) :=
  (∀ G ∈ w, Allowed xs G) ∧ (∃! U, Solves xs.sum U) ∧
  ∀ U, Solves xs.sum U → product w = U t

variable {xs : List (Operator (Wave M))}

/-- The full-space interpretation of a permitted pulse changes
neither its summand nor the duration of its evolution. -/
theorem allowed (hx : ∀ X ∈ xs, X ∈ algebra M) {G : Gate (Completion (Wave M))}
    (h : Physical {X | X ∈ xs} G) : Allowed xs (realize G) := by
  obtain ⟨A,hA,s,U,⟨hu,_,rfl⟩,_⟩ := h
  obtain ⟨g,rfl⟩ := physical_groups M A (hx _ hA)
  have hU := realize_group hu
  refine ⟨g.gen,hA,s,fun t => realize (U t),⟨hU,hU.continuous,rfl⟩,?_⟩
  intro V hv
  have hb : (fun t => retract (V t)) = U := hv.1.back.unique.trans hu.unique.symm
  funext t
  rw [← hb,realize_retract]

/-- Exact active-term product for arbitrary real quadratic
summands in the physical representation. The constant may depend
on M, all coefficients and the chosen decomposition, but the
estimate holds simultaneously for all signed times. -/
theorem exact_product (xs : List (Operator (Wave M))) (hx : ∀ X ∈ xs, X ∈ algebra M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∃ w : List (Gate (Hilbert M)),
      Solution xs t w ∧ (w.length:ℝ) ≤ C*(1+|t|) := by
  have ht := active (canonical M) (Schrodinger.available M) xs hx
  obtain ⟨hu,C,hC,hw⟩ := ht.physical
  refine ⟨C,hC,fun t => ?_⟩
  obtain ⟨w,hl,hp,he⟩ := hw t
  refine ⟨w.map realize,⟨?_,solves_unique hu,?_⟩,by rwa [List.length_map]⟩
  · intro G hG
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hG
    exact allowed hx (hp F hF)
  intro U hU
  rw [realize_product,he _ hU.back,realize_retract]

/-- Zero error on arbitrary L² inputs includes vectors outside
the common domain of the unbounded generators. -/
theorem Solution.zero_error {t : ℝ} {w : List (Gate (Hilbert M))} (h : Solution xs t w)
    {U : ℝ → Gate (Hilbert M)} (hu : Solves xs.sum U) (f : Hilbert M) :
    ‖U t f - product w f‖ = 0 := by rw [h.2.2 U hu,sub_self,norm_zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
