/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed state is outside the finite test space
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- A finite algebraic test has no occupied components at all
sufficiently high indices. -/
theorem finite_test (f : Domain) : ∀ᶠ n : ℕ in atTop, f n = 0 := by
  induction f using DFinsupp.induction with
  | h0 => exact Eventually.of_forall DFinsupp.zero_apply
  | ha i b f _ _ ih =>
    filter_upwards [ih,eventually_gt_atTop i] with n hn hi
    change (DFinsupp.single i b : Domain) n + f n = 0
    rw [DFinsupp.single_eq_of_ne hi.ne',hn,add_zero]

/-- The state for the fixed-input result is genuinely infinite.
Its first generator domains must therefore be checked separately
from the finite-support argument. -/
theorem infinite : mixture ∉ Set.range embed := by
  rintro ⟨w,hw⟩
  obtain ⟨n,hn⟩ := (finite_test w).exists
  have hx : embed w n = mixture n := congrArg (fun x : Space => x n) hw
  rw [embed_eval,hn,map_zero,mixture_eval] at hx
  have hh := congrArg norm hx
  rw [norm_zero,norm_smul,Complex.norm_real,Real.norm_of_nonneg (amplitude_range n).1.le,
    peakState,state_norm,mul_one] at hh
  exact (amplitude_range n).1.ne hh

/-- The tolerance assigned to a particular channel for a
global accuracy test. -/
def tolerance (n : ℕ) := amplitude n / 16

/-- Every channel can be individually resolved at a strictly
positive global precision. -/
theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by
  have := (amplitude_range n).1
  unfold tolerance
  positivity

/-- Exact expression for the precision sequence in powers of
the chosen resolution. -/
theorem tolerance_formula (n : ℕ) : tolerance n = 1/(16*‖raw‖*resolution n^6) := by
  unfold tolerance amplitude weight
  ring

/-- The precision sequence tends to zero in the same physical
problem without changing the input, generators or time. -/
theorem tolerance_limit : Tendsto tolerance atTop (𝓝 0) := by
  have h : Tendsto (fun n => 16*‖raw‖*resolution n^6) atTop atTop := by
    have hp := zero_lt_one.trans_le raw_norm
    have hx := (tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp large_resolution
    rw [show (fun n => 16*‖raw‖*resolution n^6) =
      fun n => resolution n^6*(16*‖raw‖) by funext;ring]
    exact hx.atTop_mul_const (by positivity)
  exact h.inv_tendsto_atTop.congr' (Eventually.of_forall (fun n => by rw [tolerance_formula,one_div]; rfl))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
