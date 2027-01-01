/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.WeakForm
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The joint Schwartz graph is a core for the full weak form domain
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


/-- Coordinate extraction on the three-component Hilbert sum
is continuous. -/
theorem component (j : Fin 3) : Continuous (fun a : Triple => a j) :=
  PiLp.continuous_apply _ _ j

/-- The weak graph conditions are closed under simultaneous
norm limits. -/
theorem closed_form (d : ℕ) : IsClosed {a : Triple | Form d (a 0) (a 1) (a 2)} := by
  have h (j : Fin 3) (A : Operator (Wave 1)) :
      IsClosed {a : Triple | Weak A (a 0) (a j)} := by
    unfold Weak
    rw [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq ((component j).inner continuous_const)
      ((component 0).inner continuous_const)
  exact (h 1 P₁).inter (h 2 (X₁^d))

/-- Every limit of the smooth graph defines a natural weak
form triple. -/
theorem form_limit {a : Triple}
    (h : a ∈ (LinearMap.range (joint d)).topologicalClosure) :
    Form d (a 0) (a 1) (a 2) := by
  refine closure_minimal ?_ (closed_form d) h
  rintro _ ⟨f,rfl⟩
  exact form_smooth d f

/-- A weak form triple orthogonal to the smooth graph vanishes.
The key ingredient is the dense range of the shifted Hamiltonian. -/
theorem Form.vanish {a : Triple} (h : Form d (a 0) (a 1) (a 2))
    (he : ∀ f : Wave 1, inner ℂ a (joint d f) = 0) : a = 0 := by
  have ha : a 0 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    refine (shifted_dense d 1).induction_on (p := fun b => inner ℂ (a 0) b = 0)
      (a 0) (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun f => ?_
    rw [pow_one,← Form.joint_pair h,he]
  have hb : Form d (a 0) 0 0 := by
    rw [ha]
    exact ⟨fun g => by rw [inner_zero_left,inner_zero_left],
      fun g => by rw [inner_zero_left,inner_zero_left]⟩
  obtain ⟨h₁,h₂⟩ := h.unique hb
  apply PiLp.ext
  intro i
  fin_cases i
  · exact ha
  · exact h₁
  exact h₂

/-- The natural weak form domain is exactly the joint graph
closure of the two smooth observables. -/
theorem form_iff {a : Triple} :
    Form d (a 0) (a 1) (a 2) ↔ a ∈ (LinearMap.range (joint d)).topologicalClosure := by
  refine ⟨fun h => ?_,form_limit⟩
  let K := (LinearMap.range (joint d)).topologicalClosure
  let _ : CompleteSpace K := (LinearMap.range (joint d)).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨b,hb,ho⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) a
  have hd : Form d ((a-b) 0) ((a-b) 1) ((a-b) 2) := h.sub (form_limit hb)
  have hz : a-b = 0 := Form.vanish hd fun f => (K.mem_orthogonal' _).mp ho _
    (subset_closure (LinearMap.mem_range_self _ f))
  rwa [sub_eq_zero.mp hz]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
