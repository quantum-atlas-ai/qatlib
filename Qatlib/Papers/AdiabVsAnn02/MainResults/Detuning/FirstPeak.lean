/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.RightBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cut converging to the first well has subexponential amplitude cost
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

/-- Propagating in just one direction through an interior band gives one
action difference, with a fixed cost for the final boundary adjustment. -/
theorem one_direction (hm : Mode q n s x) (hi : 0 < i) (hk : k+1 < n) (hik : i ≤ k)
    (ht : ∀ m, i ≤ m ∧ m ≤ k+1 → LowerTest q n s x (profile q s 1 n) m) :
    (1-exp (-1))*x i ≤ exp (n*(shape q s 1 (position n k)-shape q s 1 (position n i)))*x k := by
  have hn : 0 < n := by omega
  let f := profile q s 1 n
  have h₁ : ∀ m, i ≤ m → m ≤ k+1 → f m ≤ f (k+1) := by
    intro m hl hr
    rcases hr.eq_or_lt with e|e
    · rw [e]
    exact sub_nonneg.mp (zero_le_one.trans (profile_growth q hm.time.2 hn (hi.trans_le hl)
      e hk zero_lt_one))
  have h₂ := hm.from_left hk.le (fun m hl hr => ht m ⟨hl.le,hr.le⟩)
    h₁ hik (Nat.le_succ k)
  have h₃ : 1 ≤ f (k+1)-f k :=
    profile_growth q hm.time.2 hn (hi.trans_le hik) (Nat.lt_succ_self k) hk zero_lt_one
  have he : exp (f k-f i)*(x i*(exp (f i-f k)-exp (f i-f (k+1)))) =
      (1-exp (f k-f (k+1)))*x i := by
    rw [mul_left_comm,mul_sub,← exp_add,← exp_add,
      show f k-f i+(f i-f k) = 0 by ring,
      show f k-f i+(f i-f (k+1)) = f k-f (k+1) by ring,exp_zero,mul_comm]
  have hh := mul_le_mul_of_nonneg_left h₂ (exp_pos (f k-f i)).le
  rw [he] at hh
  rw [mul_sub]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (exp_le_exp.mpr (show f k-f (k+1) ≤ -1 by linarith only [h₃])) _)
    (hm.pos (by omega : i ≤ n)).le).trans hh

/-- If a moving site and a following cut approach the same interior
weight, the relative square costs arbitrarily little on the exponential scale. -/
theorem short_left (hU : (U : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (hm : ∀ᶠ n in U, Mode q n s (X n)) (hs : s < 1) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Tendsto (fun n => position n (I n)) U (𝓝 a))
    (hk : Tendsto (fun n => position n (P n)) U (𝓝 a)) (he : ∀ᶠ n in U, I n ≤ P n) :
    ∀ᶠ n in U, X n (I n)^2 ≤ exp (n*r)*X n (P n)^2 := by
  have hh := (shape_limit q 1 hs ha hk).sub (shape_limit q 1 hs ha hi)
  have hz := hh.const_mul 2
  rw [sub_self,mul_zero] at hz
  let d := 1-exp (-1)
  have hd : 0 < d := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have ht := absorb hU hz hr (d^2)⁻¹ 0
  have hg := right_limit hU hk
  have hs' := lower_tests hU (tendsto_const_nhds (x := s)) hs hm hi hg ha.1 ha.2 zero_lt_one
  filter_upwards [hm,he,interior_left ha.1 hi,interior_right hU ha.2 hg,hs',ht]
    with n h hn hl hv h₁ h₂
  have h₃ := one_direction h hl hv hn h₁
  have h₄ := pow_le_pow_left₀ (mul_pos hd (h.pos (by omega : I n ≤ n))).le h₃ 2
  rw [mul_pow,mul_pow,← exp_nat_mul,Nat.cast_ofNat,mul_left_comm (2:ℝ) (n:ℝ)] at h₄
  rw [pow_zero,mul_one,inv_mul_le_iff₀ (pow_pos hd 2)] at h₂
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  rw [← mul_assoc _ (exp _)]
  exact h₄.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
