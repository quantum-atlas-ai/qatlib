/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scale separation of every omitted site and boundary edge

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- A common positive margin for both physical endpoints. -/
def margin := min Oscillator.center (1-Oscillator.center)/2

/-- The limiting center lies strictly between the two endpoint layers. -/
theorem margin_pos : 0 < margin :=
  half_pos (lt_min center_in.1 (sub_pos.mpr center_in.2))

/-- Both endpoints are a fixed unscaled distance from the center on
all sufficiently long physical chains. -/
theorem endpoints : ∀ᶠ n in atTop,
    core n*point n 0 ≤ -margin ∧ margin ≤ core n*point n n := by
  have ha : 2*margin ≤ Oscillator.center := by
    rw [margin,mul_div_cancel₀ _ two_ne_zero]
    exact min_le_left _ _
  have hb : 2*margin ≤ 1-Oscillator.center := by
    rw [margin,mul_div_cancel₀ _ two_ne_zero]
    exact min_le_right _ _
  filter_upwards [((power_rate 3).zero (by decide)).eventually
    (gt_mem_nhds (mul_pos zero_lt_two margin_pos))] with n hn
  have he : core n^3 = 1/N n := (eq_div_iff (size_pos _).ne').mpr
    (by linarith only [core_cube n])
  have h₁ : pos n 0 = 1-core n^3/2 := by
    rw [pos,he,N,Nat.cast_zero]
    field_simp
    ring
  have h₂ : pos n n = core n^3/2 := by rw [pos,he,sub_self];ring
  change distance n 0 ≤ _ ∧ _ ≤ distance n n
  rw [distance_eq,distance_eq,h₁,h₂]
  constructor <;> linarith only [ha,hb,hn]

/-- Outside the shorter chain even the nearer endpoint of an omitted
link has large absolute coordinate. -/
theorem exterior : ∀ᶠ n in atTop, ∀ r : ℕ, n ≤ r → ∀ j, j ∉ window n r →
    margin ≤ core n*weightAt (site (long n) j) := by
  filter_upwards [endpoints,aligned_close] with n he hh r hr j hj
  have hp := (core_pos n).le
  have ht : Monotone (site (long n)) := fun _ _ h =>
    add_le_add_left ((location_strict _ width_pos).monotone h) _
  rw [in_window] at hj
  unfold weightAt
  by_cases hl : j < anchor n
  · have hc : site (long n) j ≤ aligned n 0 := ht (by simpa using hl.le)
    have hv := (abs_le.mp (hh 0 (Nat.zero_le n))).2
    have h : -point n 0 ≤ 1+|site (long n) j| := by
      linarith only [hc,hv,neg_le_abs (site (long n) j)]
    exact le_trans (by linarith only [he.1]) (mul_le_mul_of_nonneg_left h hp)
  have hc : aligned n n ≤ site (long n) j := ht (show anchor n+n ≤ j by omega)
  have hv := (abs_le.mp (hh n le_rfl)).1
  have h : point n n ≤ 1+|site (long n) j| := by
    linarith only [hc,hv,le_abs_self (site (long n) j)]
  exact he.2.trans (mul_le_mul_of_nonneg_left h hp)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
