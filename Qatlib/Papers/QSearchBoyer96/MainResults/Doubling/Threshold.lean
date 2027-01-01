/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Triggering on the first sufficiently large folded Fourier bin
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive


/-- k controls confidence. The threshold on folded periods is k². -/
def ready (k : ℕ) (z : Fin P) : Prop := k^2 ≤ fold z

/-- The additive amplitude term is small relative to the threshold. -/
theorem noise (hk : 16 ≤ k) : pi*k ≤ (k:ℝ)^2 := by
  have hu : (16:ℝ) ≤ k := by exact_mod_cast hk
  have he := mul_le_mul_of_nonneg_right
    (show pi ≤ (k:ℝ) by linarith [Real.pi_lt_four]) (Nat.cast_nonneg k)
  simpa only [sq] using he

/-- On a good measurement an observed trigger implies a large true signal. -/
theorem enough {z : Fin P} (hN : 0 < N) (hP : 0 < P) (hk : 16 ≤ k)
    (hz : z ∈ good N t P k) (hr : ready k z) : (k:ℝ)^2 ≤ signal N t P := by
  have hn := signal_nonneg N t P
  have he := (abs_le.mp (scaled hN hP hz)).2
  have hu : observed z ≤ signal N t P + pi*k := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he]
  have ht : (k:ℝ)^2 ≤ fold z := by exact_mod_cast (show k^2 ≤ _ from hr)
  linarith only [ht,hu,noise hk,(compare z).1]

/-- Conversely, beyond the fine grid a good label must trigger. -/
theorem fires {z : Fin P} (hN : 0 < N) (hP : 0 < P) (hk : 16 ≤ k)
    (hz : z ∈ good N t P k) (hx : 8*(k:ℝ)^2 ≤ signal N t P) : ready k z := by
  have he := (abs_le.mp (scaled hN hP hz)).1
  have hn := signal_nonneg N t P
  have hb := observed_nonneg z
  have hq := noise hk
  have hv : 4*(k:ℝ)^2 ≤ observed z := by
    apply le_of_sq_le_sq _ hb
    have hu : (pi*k)^2 ≤ ((k:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) hq _
    linarith only [he,hu,mul_le_mul_of_nonneg_left hq hn,
      mul_le_mul_of_nonneg_left hx hn, mul_le_mul_of_nonneg_left hx (sq_nonneg (k:ℝ)),
      sq_nonneg ((k:ℝ)^2)]
  have hw : (k:ℝ)^2 ≤ (fold z:ℝ) := by
    linarith only [hv,(compare z).2,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (fold z))]
  unfold ready
  exact_mod_cast hw

/-- Stopping on any good label gives the advertised count factor. -/
theorem accurate {z : Fin P} {c : ℝ} (hN : 0 < N) (hP : 0 < P)
    (hc : 4 ≤ c) (hk : 4*c ≤ k)
    (hz : z ∈ good N t P k) (hr : ready k z) : Relative N t c z := by
  have hl : 16 ≤ k := by exact_mod_cast (show (16:ℝ) ≤ k by linarith)
  exact relative hN hP hc hk (enough hN hP hl hz hr) hz

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
