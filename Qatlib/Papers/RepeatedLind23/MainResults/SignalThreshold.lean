/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalLog

@[expose] public section

/-!
# A uniform precision threshold for a fixed collision model

The number of passes is chosen by the physical error bound. It is
allowed to grow as the requested accuracy increases.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator


/-- The largest permitted target error for the logarithmic comparison. -/
def threshold (m : ℕ) (t C B : ℝ) :=
  min 1 (min (1 / (13824000 * ((m : ℝ) * (t + 2*t^2*C + 1)) ^ 2))
    (1 / Real.exp (B^2+2)))

theorem threshold_pos {m : ℕ} (hm : 0 < m) {t C : ℝ}
    (ht : 0 < t) (hc : 0 ≤ C) (B : ℝ) : 0 < threshold m t C B := by
  unfold threshold
  positivity

theorem threshold_spec {m : ℕ} {t C ε B : ℝ}
    (ht : 0 < t) (hc : 0 ≤ C) (hm : 0 < m) (he : 0 < ε)
    (hs : ε ≤ threshold m t C B) :
    let n := Thermal.rounds t C (ε/2)
    0 < n ∧ t / n ≤ 1 ∧ 1 < Real.log (1/ε) ∧
    13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1 ∧ B^2 ≤ Real.log (1/ε) := by
  intro n
  let A := t + 2*t^2*C + 1
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨hε,hκ,hb⟩ : ε ≤ 1 ∧ ε ≤ 1/(13824000 * ((m : ℝ)*A)^2) ∧
      ε ≤ 1 / Real.exp (B^2+2) := by simpa only [threshold,le_min_iff] using hs
  obtain ⟨hn,hτ,_,hk⟩ := Thermal.rounds_spec (C := C) ht (half_pos he)
  have hl : B^2 + 2 ≤ Real.log (1/ε) := by
    rw [← Real.exp_le_exp,Real.exp_log (by positivity),le_div_iff₀ he,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hb
  refine ⟨hn,hτ,by linarith [sq_nonneg B],?_,by linarith⟩
  have hu : (n : ℝ) * ε ≤ A := by
    have hh : max t (t^2*C/(ε/2)) ≤ t + t^2*C/(ε/2) :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left ht.le)
    refine (mul_le_mul_of_nonneg_right (hk.le.trans (add_le_add_left hh _)) he.le).trans ?_
    have hx : t^2*C/(ε/2) * ε = 2*t^2*C := by field_simp
    unfold A
    linarith only [hx,hε,mul_le_mul_of_nonneg_left hε ht.le]
  have hm' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) m)
  have hv := pow_le_pow_left₀ (by positivity) hm' 2
  have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ ε * 13824000 by positivity)
  exact le_trans (le_of_eq (by ring)) (h.trans (by
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp hκ))

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
