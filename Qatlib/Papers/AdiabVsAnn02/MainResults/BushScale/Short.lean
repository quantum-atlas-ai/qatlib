/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed costs on a finite chain segment in a thin window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- Every physical ordinary-spin edge is at least a quarter of the
terminal thickness in physical energy units. -/
theorem thickness_lower (hk : k < n) (hs : s < 1) :
    (1-s)*√(N n)/4 ≤ drive s*edge n k := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
  have ht : √(N n) ≤ 2*edge n k := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (mul_nonneg zero_le_two (show 0 ≤ edge n k from sqrt_nonneg _))).mp
    rw [sq_sqrt (size_pos n).le,mul_pow,(edge_squares hk.le).2,N]
    linarith only [hn,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr he)]
  rw [drive]
  linarith only [mul_le_mul_of_nonneg_left ht (sub_pos.mpr hs).le]

/-- Iterating a bounded-cost transfer over a fixed number of layers. -/
theorem short_steps (h : Band n s X) (hij : i ≤ j) (hj : j ≤ n)
    (hb : block n i s-energy n s X ≤ M) (hr : 1 ≤ r)
    (hl : M ≤ (1-s)*√(N n)/8*r) :
    smaller n s X i ≤ r^(j-i)*smaller n s X j := by
  have h₀ := sub_pos.mpr h.path.time.2
  have hx := sqrt_pos.mpr (size_pos n)
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hp (q : ℕ) : 0 ≤ smaller n s X q := le_min (h.positive 0 q).le (h.positive 1 q).le
    have he : smaller n s X k ≤ r*smaller n s X (k+1) := by
      apply le_of_mul_le_mul_left _ (show 0 < (1-s)*√(N n)/8 by positivity)
      have hh := (sub_le_sub (block_mono h.path.time (show i ≤ k+1 by omega) n)
        (le_refl (energy n s X))).trans (hb.trans hl)
      exact (mul_le_mul_of_nonneg_right
        (show (1-s)*√(N n)/8 ≤ drive s*edge n k/2 by
          linarith only [thickness_lower hj h.path.time.2]) (hp k)).trans
        ((prev_transfer h hj).trans ((mul_le_mul_of_nonneg_right hh (hp (k+1))).trans_eq
          (mul_assoc _ _ _)))
    rw [show k+1-i = k-i+1 by omega,pow_succ,mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left he (pow_nonneg (zero_le_one.trans hr) _))

/-- Root-change and ordinary-step costs together compare the required
physical amplitudes, with at most a fixed number of bounded ratios. -/
theorem short_transfer (h : Band n s X) (hij : i ≤ j) (hj : j ≤ n)
    (hb : block n i s-energy n s X ≤ M) (hr : 1 ≤ r)
    (hl : M ≤ (1-s)*√(N n)/8*r) (ht : rootLoss n i s ≤ b)
    (hm : j-i ≤ m) (c : Fin 2) : X c i ≤ b^2*r^m*X 1 j := by
  obtain ⟨a,ha⟩ := (smaller_at n i s X).1
  have hi := hij.trans hj
  have he := physical_step h hi c a
  rw [ha] at he
  have hh := (smaller_at n j s X).2 1
  rw [off_amplitude] at hh
  have hv := (short_steps h hij hj hb hr hl).trans
    (mul_le_mul (pow_le_pow_right₀ hr hm) hh
      (le_min (h.positive 0 j).le (h.positive 1 j).le) (pow_nonneg (zero_le_one.trans hr) _))
  rw [mul_assoc]
  exact he.trans (mul_le_mul (pow_le_pow_left₀
    (zero_le_one.trans (rootLoss_one hi h.path.time.2)) ht 2) hv
    (le_min (h.positive 0 i).le (h.positive 1 i).le) (sq_nonneg _))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
