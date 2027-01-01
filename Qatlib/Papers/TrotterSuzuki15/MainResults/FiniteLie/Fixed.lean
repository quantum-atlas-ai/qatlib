/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Regimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The active-height asymptotic with data-dependent constants
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {γ : J → J → J → ℝ} {gs : List (Flow D)}


open SourceTermCount
open UniformSpace (Completion)

/-- The expression in (5) is at least βt throughout the regime
specified immediately before that formula. -/
theorem cost_floor (p : ℕ) {L B y t ε : ℝ} (hL : 1 ≤ L)
    (hb : 0 ≤ B) (ht : 0 ≤ t) (he : 0 < ε) (hr : ε ≤ y*t) :
    B*t ≤ eq5Bound p L B y t ε := by
  have ht₀ : 0 < t := lt_of_le_of_ne ht fun h => by rw [← h,mul_zero] at hr; linarith
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_left (he.le.trans hr) ht₀
  let a := 1 / (2*(p:ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have hq : ε^a ≤ y^a*t^a := by
    rw [← Real.mul_rpow hy ht]
    exact Real.rpow_le_rpow he.le hr ha
  have hp : 1 ≤ (5:ℝ)^(2*p)*L^(2+1/(p:ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow hL (by positivity))
  unfold eq5Bound
  rw [le_div_iff₀ (by positivity),Real.rpow_add ht₀,Real.rpow_one]
  calc
    _ ≤ B*t*(y^a*t^a) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ (5:ℝ)^(2*p)*L^(2+1/(p:ℝ)) * (B*t*(y^a*t^a)) :=
      le_mul_of_one_le_left (by positivity) hp
    _ = _ := by unfold a; ring

/-- For fixed data the synthesized word has an exact, linear
in time cost with a representation-dependent constant. It works
on the entire Hilbert space, independently of any precision. -/
theorem Presentation.exact_cost (h : Presentation gs H γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∃ w : List (Gate (Completion D)),
    (w.length:ℝ) ≤ C*(1+|t|) ∧ ∀ z, Approximates gs z t 0 w := by
  obtain ⟨hu,C,hC,hw⟩ := h.synthesis.physical
  refine ⟨C,hC,fun t => ?_⟩
  obtain ⟨w,hc,ha,hp⟩ := hw t
  refine ⟨w,hc,fun z => ⟨hu,ha,fun U hg => ?_⟩⟩
  rw [hp _ hg,sub_self,norm_zero]

/-- For each fixed presentation with β positive, (5) with the
active-only height has a constant allowed to depend on the data.
One exact word at each time suffices for every state and precision.
The estimate includes additive overhead unless the scale is at
least one. No such uniformity over presentations is asserted. -/
theorem Presentation.fixed_bound (h : Presentation gs H γ)
    (hl : 0 < gs.length) (hb : 0 < rowMax γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∃ w : List (Gate (Completion D)),
    (∀ z, Approximates gs z t 0 w) ∧
    ∀ (v : D) (p : ℕ) (ε : ℝ), 0 < ε → ε ≤ h.activeHeight v t * t →
      let E := eq5Bound p gs.length (rowMax γ) (h.activeHeight v t) t ε
      (w.length:ℝ) ≤ C*(1+E) ∧ (1 ≤ E → (w.length:ℝ) ≤ 2*C*E) := by
  obtain ⟨C,hC,hw⟩ := h.exact_cost
  let A := C*(1+(rowMax γ)⁻¹)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,fun t ht => ?_⟩
  obtain ⟨w,hc,ha⟩ := hw t
  rw [abs_of_nonneg ht] at hc
  refine ⟨w,ha,fun v p ε he hr => ?_⟩
  let E := eq5Bound p gs.length (rowMax γ) (h.activeHeight v t) t ε
  have hf : rowMax γ * t ≤ E :=
    cost_floor p (by exact_mod_cast hl) hb.le ht he hr
  have hE : 0 ≤ E := (mul_nonneg hb.le ht).trans hf
  have ht' : t ≤ (rowMax γ)⁻¹ * E := (le_inv_mul_iff₀ hb).mpr hf
  have hm : (w.length:ℝ) ≤ A*(1+E) := by
    unfold A
    rw [mul_assoc]
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    linarith [inv_pos.mpr hb]
  exact ⟨hm,fun h' => hm.trans (by nlinarith)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
