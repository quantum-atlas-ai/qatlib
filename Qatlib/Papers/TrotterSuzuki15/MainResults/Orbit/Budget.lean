/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The precision exponent with an instance-dependent prefactor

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

/-- Factor the fixed data from the precision dependence in Eq. (5).
The multiplier may depend on C and hence on the input, the chosen
realization and order. It is independent of ε. -/
theorem budget (k L : ℕ) (hc : 0 ≤ C) (hL : 0 < L) {β y t : ℝ}
    (hb : 0 < β) (hy : 0 < y) (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ r : ℕ, 0 < r ∧ C / (r:ℝ)^(2*(k+1)) ≤ ε ∧
        ((r*(2*L*5^k):ℕ):ℝ) ≤ K * eq5Bound (k+1) L β y t ε := by
  let m := 2*L*5^k
  let n := 2*(k+1)
  let B := (C+1)^((n:ℝ)⁻¹)+1
  let E := eq5Bound (k+1) L β y t 1
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 < n := by unfold n; omega
  have hB : 0 < B := by unfold B; positivity
  have hE : 0 < E := by unfold E eq5Bound; positivity
  refine ⟨B*m/E, by positivity, fun ε he hu => ?_⟩
  obtain ⟨r,hr,he',hr'⟩ := round_up hn hc he hu
  refine ⟨r,hr,he',?_⟩
  rw [separate]
  let d := ε^((n:ℝ)⁻¹)
  have hd : 0 < d := by unfold d; positivity
  change ((r*m:ℕ):ℝ) ≤ B*m/E * (E/d)
  rw [Nat.cast_mul,← mul_div_assoc,div_mul_cancel₀ _ hE.ne',le_div_iff₀ hd,
    mul_right_comm]
  exact mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg m)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
