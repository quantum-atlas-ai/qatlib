/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Jets
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Pulses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation of raw coefficients for the physical recursion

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

/-- The domain coefficients of the pass agree with those of the total
exponential up through degree 2(k+1). No boundedness of the generator
on the Hilbert space is needed for this identity. -/
theorem match_pass (ps : List (Pulse D)) (k j : ℕ) (hj : j ≤ 2*(k+1)) :
    jets ((pass ps k).map Pulse.gen) j = letter (ps.map Pulse.gen).sum j := by
  refine (copies_jets _ _).unique
    ((copies_power (copies_list _) j).smul (j.factorial:ℝ)⁻¹) fun C => ?_
  rw [pass_matrix]
  exact recursive_suzuki_all_even_order_coefficients _ _ _ _ hj

/-- Finite control under the total generator also holds after
rescaling each active generator in the physical recursion. -/
theorem pass_control {ps : List (Pulse D)} (k : ℕ)
    (hc : ∀ p ∈ ps, ControlledBy X p.gen) :
    ∀ p ∈ pass ps k, ControlledBy X p.gen := by
  intro p hp
  obtain ⟨q,hq,a,rfl⟩ := pass_member ps k _ hp
  exact (hc q hq).scale a

/-- The finite jet evaluated on the algebraic domain, with its output
embedded term by term into the full physical Hilbert space. -/
def polynomial (e : ℕ → Operator D) (n : ℕ) (u : ℝ) (v : D) : Completion D :=
  ∑ j ∈ Finset.range n, u^j • (e j v : Completion D)

/-- With all terms below degree n retained, the physical and exact
polynomials coincide whenever n ≤ 2(k+1)+1. -/
theorem polynomial_eq (ps : List (Pulse D)) (k n : ℕ) (hn : n ≤ 2*(k+1)+1)
    (u : ℝ) (v : D) :
    polynomial (jets ((pass ps k).map Pulse.gen)) n u v =
      polynomial (letter (ps.map Pulse.gen).sum) n u v := by
  unfold polynomial
  apply Finset.sum_congr rfl
  intro j hj
  rw [match_pass ps k j (by have := Finset.mem_range.mp hj; omega)]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
