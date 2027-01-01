/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Precision

@[expose] public section

/-!
# No polynomial width and polylogarithmic accuracy factor covers the spin family
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Unscaled

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound


variable {n g : ℕ} {A : Type} [Fintype A] [DecidableEq A]

open Filter

variable {C t : ℝ}

/-- A candidate physical-time budget with arbitrary fixed integer
exponents and constant C. At n address bits there are n+2 system
wires, so polynomial factors in the two row counts are absorbed too. -/
def budget (C : ℝ) (a b n : ℕ) (t : ℝ) :=
  C*((n:ℝ)+2)^a*t*Real.log (t/tolerance n t)^b

private theorem bounds (hc : 0 ≤ C) (a b : ℕ) (hn : 1 ≤ n)
    (ht : 1 ≤ t) (hu : t ≤ n+2) :
    (548+66*((n:ℝ)+1))*budget C a b n t ≤
      (680*C*3^a*3*9^b)*(n:ℝ)^(a+b+2) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hx,hy⟩ := interval hn (zero_lt_one.trans_le ht)
  have hx' := zero_lt_one.trans hx
  have hw : (n:ℝ)+2 ≤ 3*n := by linarith only [hp]
  have ha : 548+66*((n:ℝ)+1) ≤ 680*n := by linarith only [hp]
  have hb : t ≤ 3*n := hu.trans hw
  calc
    _ ≤ (680*(n:ℝ))*(C*(3*n)^a*(3*n)*(9*n)^b) := by unfold budget; gcongr
    _ = _ := by rw [pow_add,pow_add,mul_pow,mul_pow]; ring

/-- The proposed budget fails the counting threshold simultaneously
for every physical time between one and the system width. -/
theorem too_small (hc : 0 ≤ C) (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t ≤ n+2 →
      ∀ g : ℕ, (g:ℝ) ≤ budget C a b n t → (548+66*(n+1))*g < 2^n := by
  filter_upwards [eventually_ge_atTop 1,polynomial (680*C*3^a*3*9^b) (a+b+2)]
    with n hn hp
  intro t ht hu g hg
  have h := (mul_le_mul_of_nonneg_left hg
    (show (0:ℝ) ≤ 548+66*((n:ℝ)+1) by positivity)).trans_lt
      ((bounds hc a b hn ht hu).trans_lt hp)
  exact_mod_cast h

end Qatlib.Papers.LindbladSim16.MainResults.Unscaled
