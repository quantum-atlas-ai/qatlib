/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Realization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform height inputs measured on the physical L² orbit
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

/-- The L² closure of inputs with a uniform unweighted
quadratic-action bound on the actual, unprojected orbit of U.
No assumption on particle tail probability is used. -/
def heightClass (U : ℝ → Gate (Hilbert M)) (t m : ℝ) : Set (Hilbert M) :=
  closure {z | ∃ v : Wave M, inclusion M v = z ∧ ∀ s ∈ Icc 0 t, ∃ w : Wave M,
    inclusion M w = U s z ∧ ∀ a, ‖monomial M a w‖ ≤ m}

/-- Transporting a domain gate to ordinary L² and applying it
to a Schwartz function can be evaluated before completion. -/
theorem on_domain (G : Gate (Completion (Wave M))) (v : Wave M) :
    realize G (inclusion M v) = identify M (G (v : Completion (Wave M))) := by
  rw [← identify_coe,realize,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- Every ambient solution agrees with the specified domain
action on Schwartz inputs. -/
theorem orbit_agrees {X : Flow (Wave M)} {U : ℝ → Gate (Hilbert M)}
    (hu : Solves X.gen U) (v : Wave M) (s : ℝ) :
    U s (inclusion M v) = inclusion M (X.act s v) := by
  rw [← realize_retract (U s),on_domain,hu.back.agrees,identify_coe]

variable {vs : List (Pair M → ℝ)} {C m t : ℝ}
variable {X : Flow (Wave M)} {U : ℝ → Gate (Hilbert M)}

/-- A full-orbit physical height bound gives exactly the
completion input condition used by the invariant-domain theorem. -/
theorem height_transfer (hc : 0 ≤ C) (hv : Bounded vs C) (hm : 0 ≤ m)
    (hu : Solves X.gen U) (v : Wave M)
    (hz : ∀ s ∈ Icc 0 t, ∃ w : Wave M, inclusion M w = U s (inclusion M v) ∧
      ∀ a, ‖monomial M a w‖ ≤ m) :
    (v : Completion (Wave M)) ∈ inputs (closing vs C) X t (C*m) := by
  refine ⟨v,rfl,fun s hs => ?_⟩
  obtain ⟨w,he,hw⟩ := hz s hs
  rw [orbit_agrees hu] at he
  rw [← Schrodinger.injective M he]
  exact closing_height hc hv hm w hw

/-- A single complete-space list of accuracy ε on the domain
height class gives the same uniform accuracy on its L² closure. -/
theorem uniform_transfer (hc : 0 ≤ C) (hv : Bounded vs C) (hm : 0 ≤ m)
    (hu : Solves X.gen U) {ε : ℝ} {w : List (Gate (Completion (Wave M)))}
    (hw : ∀ z ∈ closure (inputs (closing vs C) X t (C*m)),
      ‖retract (U t) z - product w z‖ ≤ ε) :
    ∀ z ∈ heightClass U t m, ‖U t z - product (w.map realize) z‖ ≤ ε := by
  let A := {z | ∃ v : Wave M, inclusion M v = z ∧ ∀ s ∈ Icc 0 t, ∃ w : Wave M,
    inclusion M w = U s z ∧ ∀ a, ‖monomial M a w‖ ≤ m}
  let B := {z | ‖U t z - product (w.map realize) z‖ ≤ ε}
  have hB : IsClosed B :=
    isClosed_le ((U t).continuous.sub (product _).continuous).norm continuous_const
  have he : A ⊆ B := by
    rintro _ ⟨v,rfl,hz⟩
    change ‖U t (inclusion M v) - product (w.map realize) (inclusion M v)‖ ≤ ε
    rw [← realize_retract (U t),realize_product,on_domain,on_domain,← map_sub,
      LinearIsometryEquiv.norm_map]
    exact hw _ (subset_closure (height_transfer hc hv hm hu v hz))
  exact fun _ hz => closure_minimal he hB hz

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
