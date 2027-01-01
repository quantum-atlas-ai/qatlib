/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Closing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical realization of the coefficient and height budgets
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

variable {vs : List (Pair M → ℝ)} {C m : ℝ}

/-- Each summand has its own domain flow with the prescribed
generator. The order and multiplicity of the list are unchanged. -/
theorem compile_list (xs : List (Operator (Wave M))) (h : ∀ X ∈ xs, X ∈ algebra M) :
    ∃ gs : List (Flow (Wave M)), gs.map Flow.gen = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons X xs ih =>
    obtain ⟨g,hg⟩ := physical_groups M X (h X List.mem_cons_self)
    obtain ⟨gs,he⟩ := ih (fun Y hy => h Y (List.mem_cons_of_mem _ hy))
    exact ⟨g::gs,by rw [List.map_cons,hg,he]⟩

/-- The actual physical list and sum satisfy the finite Lie
hypotheses for the recursive product. The rows and the generator
flow are obtained from the supplied coefficient arrays. -/
theorem realization (hc : 0 < C) (hv : Bounded vs C) :
    ∃ (gs : List (Flow (Wave M))) (X : Flow (Wave M)) (γ : Slot vs → Slot vs → Slot vs → ℝ),
      gs.map Flow.gen = terms vs ∧ X.gen = (terms vs).sum ∧
      Invariant gs X (closing vs C) γ ∧ RowBound γ (4*C) := by
  obtain ⟨gs,hg⟩ := compile_list _ (terms_mem vs)
  obtain ⟨X,hx⟩ := physical_groups M _ (sum_mem _ (terms_mem vs))
  have hb (i j) := closing_bracket hc hv i j
  unfold Row at hb
  choose γ he hr using hb
  refine ⟨gs,X,γ,hg,hx,⟨?_,closing_skew vs C,fun i j => (he i j).symm,by rw [hg,hx]⟩,hr⟩
  intro g h
  apply closing_active
  rw [← hg]
  exact List.mem_map.mpr ⟨g,h,rfl⟩

/-- Controlling every unweighted monomial on an actual input
gives the required height for the entire enlarged family. -/
theorem closing_height (hc : 0 ≤ C) (hv : Bounded vs C) (hm : 0 ≤ m)
    (z : Wave M) (hz : ∀ a, ‖monomial M a z‖ ≤ m) (i : Slot vs) :
    ‖closing vs C i z‖ ≤ C*m :=
  (closing_row hc hv i).apply_le z hm hz

/-- The implication also reverses for C>0. Thus for these scaled
rows the common height certificate is exactly equivalent to the
unweighted full-orbit quadratic height. -/
theorem closing_height_iff (hc : 0 < C) (hv : Bounded vs C) (hm : 0 ≤ m) (z : Wave M) :
    (∀ i, ‖closing vs C i z‖ ≤ C*m) ↔ ∀ a, ‖monomial M a z‖ ≤ m := by
  refine ⟨fun h a => ?_,fun h => closing_height hc.le hv hm z h⟩
  have he := h (Sum.inl a)
  rw [closing,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at he
  exact (mul_le_mul_iff_right₀ hc).mp he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
