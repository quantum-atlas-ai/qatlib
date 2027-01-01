/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.FixedImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A volume-independent gap from perfect reverse preparation

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

/-- The marked and neighboring coordinate inequalities cannot
hold together at near-unit fidelity. -/
theorem incompatible_bounds {a b c r k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ r) (hr : 0 ≤ r) (hu : r ≤ 1/64)
    (hk : 0 ≤ k) (hs : k*r ≤ 1/16) (hf : 1-r^2 ≤ a^2)
    (h1 : a ≤ c+b*k) (h2 : b*a ≤ c+b*(k*r)) : False := by
  have hx : 1/2 ≤ a := by nlinarith
  have hy : b ≤ 4*r := by
    linarith [mul_le_mul_of_nonneg_left hx hb,mul_le_mul_of_nonneg_left hs hb]
  linarith [mul_le_mul_of_nonneg_right hy hk]

/-- A tolerance depending only on dimension. -/
def margin (d : ℕ) : ℝ := (64*(d:ℝ))⁻¹

/-- For fixed d > 0 and sufficiently large side, even a time and
hopping rate chosen separately at each volume cannot make the
single uninterrupted walk succeed with probability tending to one. -/
theorem bare_gap (hn : 1 < n) (hd : 0 < d) (hs : 64*d ≤ Real.sqrt ((n:ℝ)^d))
    (γ : ℝ) (w : V n d) (t : ℝ) :
    success γ w t < 1-margin d ^ 2 := by
  have hv : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm : 0 < margin d := by unfold margin;positivity
  have hu : margin d ≤ 1/64 := by
    rw [margin,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hk : (4*d:ℝ)*margin d ≤ 1/16 := by
    unfold margin
    field_simp
    norm_num
  by_contra! hh
  rw [success,← mark_evolved] at hh
  exact incompatible_bounds (norm_nonneg _) (abs_nonneg γ)
    (inv_anti₀ (by positivity) hs) hm.le hu (by positivity) hk hh
    (mark_cap γ w t) (hopping_cap hn hd γ w t hm.le hh)

/-- An explicit asymptotic obstruction to preparing the uniform state
to arbitrary accuracy by reversing the bare search walk. It holds
simultaneously for every time, rate and known starting site. -/
theorem reverse_gap (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ (γ : ℝ) (w : V n d) (t : ℝ),
        ‖Inner (Uniform (V n d)) (HamiltonianEvolution (H γ w) (-t) *ᵥ Ket w)‖^2 <
          1-ε := by
  have hε : 0 < margin d := by unfold margin; positivity
  have ht : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)^d)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop)
  refine ⟨margin d ^ 2,sq_pos_of_pos hε,?_⟩
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop (64*(d:ℝ)))]
    with n hn hs
  intro inst γ w t
  rw [reverse_probability]
  exact bare_gap hn hd hs γ w t

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
