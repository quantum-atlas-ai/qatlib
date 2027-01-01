/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalFactor
public import Qatlib.Papers.RepeatedLind23.MainResults.PhysicalQueries

@[expose] public section

/-!
# Physical mass and the normalized duration of a signal word

The only factor that grows when the step shrinks is the interaction
mass. Multiplication by the actual duration keeps the signal time bounded.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D L K m n : ℕ}

theorem interaction_nonneg (v : Terms D K) : 0 ≤ interactionMass v :=
  mul_nonneg (by norm_num) (coefficientMass_nonneg _)

/-- The coefficient list realizes Eq. (50), with the magnitude of a signed
bath frequency. -/
theorem physical_mass (m : ℕ) (a : Terms D L) (v : Terms D K) (ω : ℝ)
    {t : ℝ} (ht : 0 < t) (hn : 0 < n) :
    coefficientMass (weight m a v ω (t/n)) =
      physicalStepAlphaNorm (coefficientMass a.coeff) (interactionMass v) |ω| m n t := by
  rw [mass,physicalStepAlphaNorm,Real.sqrt_div ht.le,Real.sqrt_div (by positivity)]
  field_simp
  ring

/-- A duration-independent bound for `max (2 |ατ|) 1` on `0 < τ ≤ 1`. -/
def scale (a : Terms D L) (v : Terms D K) (ω : ℝ) :=
  max (2 * (coefficientMass a.coeff + |ω| + interactionMass v)) 1

theorem scaled_time (hm : 0 < m) (a : Terms D L) (v : Terms D K) (ω : ℝ)
    {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    max (2 * |coefficientMass (weight m a v ω τ) * τ|) 1 ≤ scale a v ω := by
  rw [abs_of_nonneg (mul_nonneg (coefficientMass_nonneg _) ht.le),mass]
  refine max_le_max (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  rw [add_mul,show interactionMass v / Real.sqrt τ * τ = Real.sqrt τ * interactionMass v by
    calc
      _ = τ / Real.sqrt τ * interactionMass v := by ring
      _ = _ := by rw [Real.div_sqrt]]
  refine add_le_add ?_ ?_
  · exact (mul_le_of_le_one_right (add_nonneg (div_nonneg (coefficientMass_nonneg _)
      (by positivity)) (abs_nonneg _)) hs).trans (add_le_add_left
        (div_le_self (coefficientMass_nonneg _) (by exact_mod_cast hm)) _)
  · exact mul_le_of_le_one_left (interaction_nonneg _) (Real.sqrt_le_one.mpr hs)

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
