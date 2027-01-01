/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Minimization over actual recursive pulse counts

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

/-- Attainable costs of the physical recursive lists, with both the
order and number of repeated blocks allowed to vary. -/
def costs (ps : List (Pulse D)) (U : ℝ → Gate (Completion D))
    (v : D) (t ε : ℝ) : Set ℕ :=
  {m | ∃ k r : ℕ, Accurate ps U v t ε k r ∧ (sequence ps k r t).length = m}

/-- The least cost for this input. Attainment is proved below for
positive tolerances in the finite Lie setting. -/
def leastCost (ps : List (Pulse D)) (U : ℝ → Gate (Completion D))
    (v : D) (t ε : ℝ) : ℕ :=
  sInf (costs ps U v t ε)

/-- A precision estimate with an arbitrary but fixed order and the
actual integer length on the left. The constant can vary with k. -/
theorem precision (hU : Generated X U) (hz : Along U v z (Icc 0 t)) (ht : 0 ≤ t)
    {ps : List (Pulse D)} (hx : X = (ps.map Pulse.gen).sum)
    (hs : ∀ p ∈ ps, ControlledBy X p.gen) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ r : ℕ, Accurate ps U v t ε k r ∧
        ((sequence ps k r t).length:ℝ) * ε^(((2*(k+1):ℕ):ℝ)⁻¹) ≤ K := by
  obtain ⟨C,hc,he⟩ := rate hU hz ht hx hs k
  let n := 2*(k+1)
  let B := (C+1)^((n:ℝ)⁻¹)+1
  let m := 2*ps.length*5^k
  refine ⟨B*m, by unfold B; positivity, fun ε hε hu => ?_⟩
  obtain ⟨r,hr,hd,hn⟩ := round_up (show 0 < n by unfold n; omega) hc hε hu
  refine ⟨r,⟨hr,length ps k r t,allowed ps k r t,(he r hr).trans hd⟩,?_⟩
  rw [length,Nat.cast_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg m)

/-- The least cost is attained by a finite list even at tolerances
larger than one, without a uniform estimate on constants across orders. -/
theorem attained (hU : Generated X U) (hz : Along U v z (Icc 0 t)) (ht : 0 ≤ t)
    {ps : List (Pulse D)} (hx : X = (ps.map Pulse.gen).sum)
    (hs : ∀ p ∈ ps, ControlledBy X p.gen) {ε : ℝ} (he : 0 < ε) :
    leastCost ps U v t ε ∈ costs ps U v t ε := by
  obtain ⟨_,_,hp⟩ := precision hU hz ht hx hs 0
  obtain ⟨r,hr,_⟩ := hp (min ε 1) (lt_min he zero_lt_one) (min_le_right _ _)
  obtain ⟨hr,h₁,h₂,h₃⟩ := hr
  exact Nat.sInf_mem ⟨_,0,r,⟨hr,h₁,h₂,h₃.trans (min_le_left _ _)⟩,rfl⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
