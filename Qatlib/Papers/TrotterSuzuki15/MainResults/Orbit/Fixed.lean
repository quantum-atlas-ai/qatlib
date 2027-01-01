/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Global
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed-instance precision exponent in the finite Lie case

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

open SourceTermCount

/-- A physical witness with the exact recursive count and only the
specified active groups. The error concerns the true vector, so its
global phase is part of the comparison. -/
def Accurate (ps : List (Pulse D)) (U : ℝ → Gate (Completion D)) (v : D)
    (t ε : ℝ) (k r : ℕ) : Prop :=
  let gs := sequence ps k r t
  0 < r ∧ gs.length = r*(2*ps.length*5^k) ∧
    (∀ G ∈ gs, ∃ p ∈ ps, ∃ a : ℝ, G = p.act (a*(t/r))) ∧
    ‖product gs (v : Completion D) - U t v‖ ≤ ε

/-- With fixed data and positive parameters β and y, the right-hand
side of (5) has the correct precision exponent on a trajectory in the
common raw-product domain. The existential constant may depend on the
state, time, order and realization. This gives neither the specific
ceiling (14) nor a uniform bound in those other parameters. -/
theorem fixed_cost (hU : Generated X U) (hz : Along U v z (Icc 0 t)) (ht : 0 < t)
    {ps : List (Pulse D)} (hl : 0 < ps.length) (hx : X = (ps.map Pulse.gen).sum)
    (hs : ∀ i, Skew (H i)) (hc : ∀ i j, ad (H i) (H j) ∈ hull H)
    (hm : ∀ p ∈ ps, p.gen ∈ hull H) (k : ℕ) {β y : ℝ} (hb : 0 < β) (hy : 0 < y) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ r : ℕ, Accurate ps U v t ε k r ∧
        ((sequence ps k r t).length:ℝ) ≤ K * eq5Bound (k+1) ps.length β y t ε := by
  obtain ⟨C,hC,he⟩ := finite_rate hU hz ht.le hx hs hc hm k
  obtain ⟨K,hK,hb'⟩ := budget k _ hC hl hb hy ht
  refine ⟨K,hK,fun ε hε hu => ?_⟩
  obtain ⟨r,hr,ha,hq⟩ := hb' ε hε hu
  refine ⟨r,⟨hr,length ps k r t,allowed ps k r t,(he r hr).trans ha⟩,?_⟩
  rwa [length]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
