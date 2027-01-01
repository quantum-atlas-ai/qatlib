/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Errors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform local defect on the shifted exact inputs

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

/-- One physical order-2(k+1) pass approximates the true group with
an error of order 2(k+1)+1 on every exact trajectory input. -/
theorem defect (hU : Generated X U) (hz : Along U v z (Icc a b)) (hab : a ≤ b)
    {ps : List (Pulse D)} (hx : X = (ps.map Pulse.gen).sum)
    (hs : ∀ p ∈ ps, ControlledBy X p.gen) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t : ℝ, 0 ≤ t →
      ‖applyList (pass ps k) t (z s) - U t (z s)‖ ≤ C * t^(2*(k+1)+1) := by
  let n := 2*(k+1)+1
  obtain ⟨C,hc,he⟩ :=
    word_error hU hz hab (pass_control k hs) (show 0 < n by unfold n; omega)
  obtain ⟨M,hm,hm'⟩ := ((self_control (skew hU)).power n).bound hU hz hab
  refine ⟨C+M, add_nonneg hc hm, fun s hs' t ht => ?_⟩
  have hw := he s hs' t ht
  rw [polynomial_eq ps k n le_rfl, ← hx] at hw
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (polynomial (letter X) n t (z s)) _).trans
    (add_le_add hw ?_)
  rw [norm_sub_rev]
  exact pulse_bound hU _ _ ht (hm' s hs')

/-- The finite Lie hypotheses supply exactly the family control used
in the local defect proof. -/
theorem lie_control {ps : List (Pulse D)} (hx : X = (ps.map Pulse.gen).sum)
    (hs : ∀ i, Skew (H i)) (hc : ∀ i j, ad (H i) (H j) ∈ hull H)
    (hm : ∀ p ∈ ps, p.gen ∈ hull H) : ∀ p ∈ ps, ControlledBy X p.gen := by
  have ht : X ∈ hull H := by
    rw [hx]
    clear hx
    induction ps with
    | nil => exact Submodule.zero_mem _
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons]
      exact Submodule.add_mem _ (hm p (List.mem_cons_self ..))
        (ih (fun q hq => hm q (List.mem_cons_of_mem _ hq)))
  exact fun p hp => finite_lie hs hc ht (hm p hp)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
