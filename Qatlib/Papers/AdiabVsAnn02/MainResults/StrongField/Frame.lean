/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ordered stationary one-site frames for positive strong fields

P and Q are the longitudinal polarizations of ordinary bits and the
root. Their positive transverse components are r and h. We keep the
root splitting divided by the remaining interpolation fraction so that
its limit is regular even at the terminal end.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Matrix Coherent Tunneling BushGap Finset
variable {n : ℕ} {d s : ℝ}

/-- A simultaneous pair of ordinary-bit and root axes, in the
normalization used for the excitation coordinates of Eq. (49). -/
structure Frame (d s : ℝ) where
  /-- Ordinary-bit longitudinal polarization. -/
  P : ℝ
  /-- Root longitudinal polarization. -/
  Q : ℝ
  /-- Ordinary-bit transverse component. -/
  r : ℝ
  /-- Root transverse component. -/
  h : ℝ
  /-- Splitting for an ordinary bit in the mean root field. -/
  L : ℝ
  /-- Root splitting per leaf, divided by 1−s. -/
  S : ℝ
  /-- Ratio of the longitudinal interpolation factor to twice the leaf splitting. -/
  H : ℝ
  /-- The root multiplier is fixed above one. -/
  strong : 1 < d
  /-- Before the final point both transverse terms are nonzero. -/
  time : s ∈ Set.Ico (0:ℝ) 1
  /-- The root polarization is nonnegative. -/
  q_nonneg : 0 ≤ Q
  /-- The ordinary bit has at least the polarization of the root. -/
  ordered : Q ≤ P
  /-- The ordinary bit is not fully polarized. -/
  p_lt : P < 1
  /-- The ordinary-bit transverse component is positive. -/
  r_pos : 0 < r
  /-- The root transverse component is positive. -/
  h_pos : 0 < h
  /-- The ordinary-bit axis has length one. -/
  leaf_unit : P^2 + r^2 = 1
  /-- The root axis has length one. -/
  root_unit : Q^2 + h^2 = 1
  /-- The actual remaining transverse fraction is 1−s. -/
  leaf_transverse : L*r = 1-s
  /-- The normalized root field is the physical multiplier d. -/
  root_transverse : S*h = d
  /-- The scaled longitudinal factor is expressed through the ordinary-bit splitting. -/
  longitudinal : 2*L*H = s
  /-- The root occupancy specifies the ordinary-bit bias. -/
  response : P = H*(1-Q)
  /-- The ordinary-bit occupancy specifies the root bias. -/
  back : S*r*Q = H*(1-P)

/-- Every physical parameter of the open strong-field path admits
the required frame. No prior spectral information is used. -/
theorem frame_exists (hd : 1 < d) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    Nonempty (Frame d s) := by
  obtain ⟨p,q,hq,ho,hp,hl,hr⟩ := axes hd.le hs
  let A := split (2*(1-s)) (s*(1-q))
  let B := split (2*d*(1-s)) (s*(1-p))
  have hc := sub_pos.mpr hs.2
  have hD := zero_lt_one.trans hd
  have ha : 0 < A := split_pos (by positivity) _
  have hb : 0 < B := split_pos (by positivity) _
  have h₀ := circle (by positivity : 0 < 2*(1-s)) (s*(1-q))
  have h₁ := circle (by positivity : 0 < 2*d*(1-s)) (s*(1-p))
  change p = s*(1-q)/A at hl
  change q = s*(1-p)/B at hr
  refine ⟨⟨p,q,2*(1-s)/A,2*d*(1-s)/B,A/2,B/(2*(1-s)),s/A,
    hd,hs,hq,ho,hp,by positivity,by positivity,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hl]
    exact h₀
  · rw [hr]
    exact h₁
  · field_simp
  · field_simp
  · field_simp
  · rw [hl]
    ring
  · rw [hr]
    field_simp

namespace Frame

variable (F : Frame d s)

include F in
/-- The remaining ordinary-bit transverse coefficient is positive. -/
theorem c_pos : 0 < 1-s := sub_pos.mpr F.time.2

/-- Positivity of the single-leaf splitting. -/
theorem L_pos : 0 < F.L :=
  pos_of_mul_pos_left (F.c_pos.trans_eq F.leaf_transverse.symm) F.r_pos.le

/-- Positivity of the normalized root splitting. -/
theorem S_pos : 0 < F.S :=
  pos_of_mul_pos_left ((zero_lt_one.trans F.strong).trans_eq F.root_transverse.symm) F.h_pos.le

/-- Nonnegative longitudinal ratio. -/
theorem H_nonneg : 0 ≤ F.H :=
  nonneg_of_mul_nonneg_right (F.time.1.trans_eq F.longitudinal.symm)
    (mul_pos (by norm_num) F.L_pos)

/-- The ordinary polarization is nonnegative. -/
theorem P_nonneg : 0 ≤ F.P := F.q_nonneg.trans F.ordered

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
