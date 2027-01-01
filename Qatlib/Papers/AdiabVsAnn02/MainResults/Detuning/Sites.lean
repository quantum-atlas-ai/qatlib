/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Blend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two compatible contributions at each site of the finite chain
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- Charge from edge i to site i. -/
def outgoing (n i : ℕ) (s p δ : ℝ) :=
  mix (cutoff p δ (position n i)) (forward s p (position n i) (1/n)) (nextBond n i s)

/-- Charge from the preceding edge to site i. -/
def incoming (n i : ℕ) (s p δ : ℝ) :=
  mix (cutoff p δ (position n i-1/(n:ℝ)))
    (backward s p (position n i) (1/n)) (prevBond n i s)

/-- The interpolation uses one and the same weight at both ends of a given edge. -/
theorem pair_inequality (hp : p ∈ Set.Ioo (0:ℝ) 1) (hn : 1000000 ≤ n)
    (hi : i < n) (hs : s < 1) (δ x y : ℝ) :
    2*nextBond n i s*x*y ≤ outgoing n i s p δ*x^2+incoming n (i+1) s p δ*y^2 := by
  have he := allocation_nonneg hp hn hi hs
  rw [outgoing,incoming,show position n (i+1)-1/(n:ℝ) = position n i by
    rw [position_step,add_sub_cancel_right],prevBond,ite_eq_right (Nat.succ_ne_zero i),
    Nat.add_sub_cancel]
  exact mix_allocate (cutoff_range _ _ _) he.1 he.2 (next_nonneg _ _ hs.le)
    (allocation_product hp (by omega) hi.le s) x y

/-- The missing outgoing edge at the terminal site has zero charge. -/
theorem outgoing_last (hn : 0 < n) (s p δ : ℝ) : outgoing n n s p δ = 0 := by
  have hh : position n n = 1 := div_self (by positivity : (n:ℝ) ≠ 0)
  simp [outgoing,mix,forward,next_last,hh]

/-- The incoming charge at an interior site is nonnegative independently
of the component of the vector at its predecessor. -/
theorem incoming_nonneg (hp : p ∈ Set.Ioo (0:ℝ) 1) (hn : 1000000 ≤ n)
    (hi : i ≤ n) (hs : s < 1) (δ : ℝ) : 0 ≤ incoming n i s p δ := by
  apply mix_nonneg (cutoff_range _ _ _) _ (prev_nonneg _ _ hs.le)
  cases i with
  | zero => simp [backward,position]
  | succ i => exact (allocation_nonneg hp hn hi hs).2

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
