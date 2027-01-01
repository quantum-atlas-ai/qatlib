/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The dense number core determines the infinitesimal evolution law
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


open scoped ContDiff

/-- The one-parameter unitary group generated on finite occupation
vectors by the indicated square of position or momentum. Only the
infinitesimal action at zero on this dense core is specified. -/
structure Evolves (a : Axis) (U : ℝ → Gate) : Prop where
  /-- Zero time changes no vector. -/
  zero : ∀ v, U 0 v = v
  /-- Composition adds physical durations. -/
  add : ∀ s t v, U (s+t) v = U s (U t v)
  /-- Every sufficiently large truncation represents the same finite
  derivative on the selected number vector. -/
  derivative : ∀ {m D : ℕ} {v : State}, Low m v → m+2 ≤ D →
    HasDerivAt (fun u => U u v) (lift (a.op D) v) 0

/-- The constructed unitary family evolves under the specified
physical operator on its finite number core. -/
theorem Axis.evolves (a : Axis) : Evolves a a.pulse where
  zero := a.flow_zero
  add := a.flow_add
  derivative := by
    intro m D v hv hd
    have h0 : a.pulse 0 (lift (a.op D) v) = lift (a.op D) v := a.flow_zero _
    exact h0 ▸ a.derivative hv hd 0

variable {a : Axis} {U : ℝ → Gate}

/-- The generator identity at the origin propagates to all times. -/
theorem Evolves.derivative_at (h : Evolves a U) {m D : ℕ} {v : State}
    (hv : Low m v) (hd : m+2 ≤ D) (s : ℝ) :
    HasDerivAt (fun u => U u v) (U s (lift (a.op D) v)) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp (h.derivative hv hd)
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp h0 hc] with t ht
  rw [h.add,gate_remainder,dist_eq_norm,sub_add_eq_sub_sub]
  simpa only [zero_add,h.zero] using ht

/-- Derivatives on each low input are powers of the same number
operator at any cutoff containing all walks of the required degree. -/
theorem Evolves.iterated (h : Evolves a U) {m D : ℕ} {v : State}
    (hv : Low m v) (n : ℕ) (hd : m+2*n ≤ D) :
    iteratedDeriv n (fun t => U t v) = fun t => U t (lift ((a.op D)^n) v) := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero,pow_zero,lift_one,hv.pad_cut (show m ≤ D by omega)]
  | succ n ih =>
    have hn : m+2*n ≤ D := by omega
    obtain ⟨w,hw,he⟩ := Local.pow a.locality n hv
    have hl : Low (m+2*n) (lift ((a.op D)^n) v) := by rw [he D hn]; exact hw
    rw [iteratedDeriv_succ,ih hn,pow_succ',lift_mul]
    funext t
    exact (h.derivative_at hl (D := D) (by omega) t).deriv

/-- The group trajectory of every finite number vector is smooth,
without postulating higher derivatives or analytic continuation. -/
theorem Evolves.smooth (h : Evolves a U) {m : ℕ} {v : State}
    (hv : Low m v) : ContDiff ℝ ∞ (fun t => U t v) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [h.iterated hv j le_rfl]
  obtain ⟨w,hw,he⟩ := Local.pow a.locality j hv
  rw [he _ le_rfl]
  exact fun t => (h.derivative_at hw le_rfl t).differentiableAt

/-- The unitary group is strongly continuous on arbitrary Hilbert
vectors by one uniform-in-time approximation from the core. -/
theorem Evolves.continuous (h : Evolves a U) (v : State) : Continuous (fun t => U t v) := by
  let F : ℕ → ℝ → State := fun m t => U t (pad m (cut m v))
  have hc (m : ℕ) : Continuous (F m) := (h.smooth (pad_low m _)).continuous
  have hu : TendstoUniformly F (fun t => U t v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(pad_cut_limit v).eventually (Metric.ball_mem_nhds v hε)] with n hn t
    rw [show F n t = U t (pad n (cut n v)) from rfl,(U t).dist_map,dist_comm]
    exact hn
  exact hu.continuous (Eventually.of_forall hc).frequently

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
