/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Execution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A ceiling for a fixed-input error constant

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

/-- Rounding up a positive root gives an admissible segment count.
The constant C here is an actual error bound for a particular input. -/
theorem round_up {n : ℕ} (hn : 0 < n) (hc : 0 ≤ C) {ε : ℝ}
    (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ C / (r:ℝ)^n ≤ ε ∧
    (r:ℝ) * ε^((n:ℝ)⁻¹) ≤ (C+1)^((n:ℝ)⁻¹) + 1 := by
  let d : ℝ := ε^((n:ℝ)⁻¹)
  let B : ℝ := (C+1)^((n:ℝ)⁻¹)
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < B := by unfold B; positivity
  have h₁ : d ≤ 1 := Real.rpow_le_one he.le hu (by positivity)
  let r := ⌈B/d⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (div_pos hb hd)
  have hl : B ≤ (r:ℝ)*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hx := pow_le_pow_left₀ hb.le hl n
  have hB : B^n = C+1 := Real.rpow_inv_natCast_pow (by positivity) hn.ne'
  have hD : d^n = ε := Real.rpow_inv_natCast_pow he.le hn.ne'
  rw [hB,mul_pow,hD,mul_comm] at hx
  refine ⟨r,hr,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  have hr' : (r:ℝ) < B/d + 1 := Nat.ceil_lt_add_one (div_pos hb hd).le
  change (r:ℝ)*d ≤ B+1
  have hp := mul_lt_mul_of_pos_right hr' hd
  rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at hp
  exact hp.le.trans (add_le_add_right h₁ _)

/-- The dependence on ε in the displayed expression (5) can be
factored from its fixed positive coefficient. -/
theorem separate (k : ℕ) (L β y t ε : ℝ) :
    eq5Bound (k+1) L β y t ε =
      eq5Bound (k+1) L β y t 1 / ε^(((2*(k+1):ℕ):ℝ)⁻¹) := by
  unfold eq5Bound
  rw [Real.one_rpow,div_one]
  push_cast
  simp only [one_div]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
