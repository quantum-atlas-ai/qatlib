/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Step
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# State-dependent rate for a fixed raw-product trajectory

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- For fixed operators, realization, state, target time and order,
the actual prescribed r-block error is at most C/r^(2p). The constant
does not depend on the number of segments or on a requested tolerance. -/
theorem rate (hU : Generated X U) (hz : Along U v z (Icc 0 t)) (ht : 0 ≤ t)
    {ps : List (Pulse D)} (hx : X = (ps.map Pulse.gen).sum)
    (hs : ∀ p ∈ ps, ControlledBy X p.gen) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 0 < r →
      ‖product (sequence ps k r t) (v : Completion D) - U t v‖ ≤ C / (r:ℝ)^(2*(k+1)) := by
  obtain ⟨C,hc,he⟩ := defect hU hz ht hx hs k
  refine ⟨C*t^(2*(k+1)+1), by positivity, fun r hr => ?_⟩
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hw : (r:ℝ)*(t/r) = t := by field_simp
  have hd : 0 ≤ t/r := by positivity
  let gs := (pass ps k).map fun p => p.act (t/r)
  have step (s : ℝ) (h' : s ∈ Icc 0 t) :
      ‖product gs (z s) - U (t/r) (z s)‖ ≤ C*(t/r)^(2*(k+1)+1) := by
    change ‖applyList (pass ps k) (t/r) (z s) - U (t/r) (z s)‖ ≤ _
    exact he s h' _ hd
  have h := propagate hU hz gs hd step r hw.le
  rw [hw] at h
  unfold sequence
  exact h.trans_eq (mesh hr' t C (2*(k+1)))

/-- Sufficient hypotheses in the language of the finite Lie
generators of (1). Only the exact input orbit must stay in the domain. -/
theorem finite_rate (hU : Generated X U) (hz : Along U v z (Icc 0 t)) (ht : 0 ≤ t)
    {ps : List (Pulse D)} (hx : X = (ps.map Pulse.gen).sum)
    (hs : ∀ i, Skew (H i)) (hc : ∀ i j, ad (H i) (H j) ∈ hull H)
    (hm : ∀ p ∈ ps, p.gen ∈ hull H) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 0 < r →
      ‖product (sequence ps k r t) (v : Completion D) - U t v‖ ≤ C / (r:ℝ)^(2*(k+1)) :=
  rate hU hz ht hx (lie_control hx hs hc hm) k

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
