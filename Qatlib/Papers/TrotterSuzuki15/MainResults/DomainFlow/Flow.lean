/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real-time pulses generated on a common invariant domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The unitary group of the invariant domain in its inherited norm.
No completeness is imposed on that domain. -/
abbrev Gate (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] := D ≃ₗᵢ[ℂ] D

/-- A one-parameter group on the common domain, with an algebraic
generator determined by its strong derivative at zero. -/
structure Flow (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] where
  /-- The infinitesimal generator on the invariant domain. -/
  gen : Operator D
  /-- The isometric automorphism at each real duration. -/
  act : ℝ → Gate D
  /-- The zero pulse is the identity. -/
  zero : ∀ v, act 0 v = v
  /-- Concatenation adds durations. -/
  add : ∀ s t v, act (s+t) v = act s (act t v)
  /-- The group is differentiable on every vector of the common domain. -/
  origin : ∀ v, HasDerivAt (fun s => act s v) (gen v) 0

/-- A time reversal is an exact inverse on the entire domain. -/
theorem Flow.cancel (g : Flow D) (t : ℝ) (v : D) : g.act (-t) (g.act t v) = v := by
  rw [← g.add,neg_add_cancel,g.zero]

/-- Real scalar multiplication commutes with each complex-linear pulse. -/
theorem Flow.real_smul (g : Flow D) (t a : ℝ) (v : D) :
    g.act t (a • v) = a • g.act t v :=
  map_smul ((g.act t).toLinearEquiv.toLinearMap.restrictScalars ℝ) a v

/-- Translate the defining derivative to any real time with the
generator on the input side of the pulse. -/
theorem Flow.velocity (g : Flow D) (v : D) (t : ℝ) :
    HasDerivAt (fun s => g.act s v) (g.act t (g.gen v)) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp (g.origin v)
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp h0 hc] with s hs
  rw [g.add,← g.real_smul,← map_sub,← map_sub,LinearIsometryEquiv.norm_map]
  simpa only [zero_add,g.zero] using hs

/-- The infinitesimal generator commutes with its own group. -/
theorem Flow.commutes (g : Flow D) (v : D) (t : ℝ) :
    g.gen (g.act t v) = g.act t (g.gen v) := by
  have hd := g.velocity v t
  apply (g.origin (g.act t v)).unique
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [zero_add,g.zero,← g.add,add_comm t] using hd

/-- Rescaling a time parameter, including by a negative number,
multiplies its generator by the same scalar. -/
def Flow.scale (a : ℝ) (g : Flow D) : Flow D where
  gen := a • g.gen
  act s := g.act (a*s)
  zero := by simp [g.zero]
  add := by intro s t v; rw [mul_add,g.add]
  origin := by
    intro v
    have ha := (hasDerivAt_id' (0:ℝ)).const_mul a
    have he : HasDerivAt (fun s => g.act s v) (g.gen v) (a*0) := by
      rw [mul_zero]; exact g.origin v
    simpa only [Function.comp_def,mul_one,LinearMap.smul_apply] using he.scomp 0 ha

/-- Two successive rescalings are a single real-time pulse. -/
theorem Flow.scale_scale (a b : ℝ) (g : Flow D) :
    (g.scale b).scale a = g.scale (a*b) := by
  unfold scale
  simp only [smul_smul,← mul_assoc,mul_comm b a]

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
