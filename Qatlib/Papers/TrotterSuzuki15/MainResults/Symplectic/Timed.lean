/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Global synthesis and the dependence on signed time
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

open UniformSpace (Completion)

/-- Exact, active-only domain synthesis with cost growing at most
linearly in absolute duration. The constant is chosen after the
pulse set and generator, before the time or any input state. -/
def Timed (S : Set (Operator D)) (X : Operator D) :=
  ∃ g : Flow D, g.gen = X ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∃ n : ℕ,
    Written S n (g.act t) ∧ (n:ℝ) ≤ C*(1+|t|)

variable {W : ℝ → Gate D} {X : Operator D} {S : Set (Operator D)}

/-- Rescale a local solution to the fixed standard short interval,
retaining the action on the entire common domain. -/
theorem rescale (h₀ : W 0 = 1) (h : ∀ᶠ t in 𝓝 (0:ℝ), Along W t X) :
    ∃ r : ℝ, 0 < r ∧ Short (fun s => W (r*s)) (r • X) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,hr,⟨by simp only [mul_zero,h₀],fun t ht v => ?_⟩⟩
  have hm : r*t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (by linarith)
  have he : Along W (r*t) X := hs hm
  simpa only [Function.comp_def,mul_one,LinearMap.smul_apply] using!
    (he v).scomp t ((hasDerivAt_id' t).const_mul r)

/-- A uniform finite implementation near zero gives a group
for every signed time with an explicit subdivision estimate. -/
theorem timed_of_local {n : ℕ} (h₀ : W 0 = 1) (h : ∀ᶠ t in 𝓝 (0:ℝ), Along W t X)
    (hw : ∀ t, Written S n (W t)) : Timed S X := by
  obtain ⟨r,hr,hs⟩ := rescale h₀ h
  let g := globalFlow (fun s => W (r*s)) (r • X) hs
  refine ⟨g.scale r⁻¹,?_,2*(1+|r⁻¹|)*(n+1:ℝ),by positivity,fun t => ?_⟩
  · change r⁻¹ • r • X = X
    exact inv_smul_smul₀ hr.ne' X
  let u := r⁻¹*t
  refine ⟨slices u*n,(hw (r*(u/slices u))).pow _,?_⟩
  rw [Nat.cast_mul]
  have h₁ : 1+|u| ≤ (1+|r⁻¹|)*(1+|t|) := by
    rw [show |u| = |r⁻¹| * |t| from abs_mul _ _]
    linarith [abs_nonneg t,abs_nonneg r⁻¹]
  calc
    _ ≤ 2*((1+|r⁻¹|)*(1+|t|))*(n+1:ℝ) := mul_le_mul
      ((slices_le u).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
      (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- One exact word on the full Hilbert space, valid for all
inputs simultaneously, and uniqueness of the generated group. -/
theorem Timed.physical (h : Timed S X) :
    (∃! U, Generated X U) ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ∃ w : List (Gate (Completion D)), (w.length:ℝ) ≤ C*(1+|t|) ∧
        (∀ G ∈ w, Physical S G) ∧ ∀ U, Generated X U → product w = U t := by
  obtain ⟨g,rfl,C,hC,hw⟩ := h
  refine ⟨⟨_,g.generated,fun _ hU => hU.unique⟩,C,hC,fun t => ?_⟩
  obtain ⟨n,hn,hb⟩ := hw t
  obtain ⟨w,hl,hp,he⟩ := hn.physical
  refine ⟨w,(Nat.cast_le.mpr hl).trans hb,hp,fun U hU => ?_⟩
  rw [hU.unique]
  exact he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
