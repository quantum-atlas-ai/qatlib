/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real harmonic, free and inverted oscillator durations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Filter Set
open scoped Topology


/-- The cosine-type solution for a real squared frequency. Negative
squared frequency is included for the unstable collective mode. -/
def cosine (a s : ℝ) :=
  if 0 < a then Real.cos (Real.sqrt a*s)
  else if a = 0 then 1 else Real.cosh (Real.sqrt (-a)*s)

/-- The sine-type solution with initial derivative one. It is
exactly free propagation at a vanishing squared frequency. -/
def sine (a s : ℝ) :=
  if 0 < a then Real.sin (Real.sqrt a*s) / Real.sqrt a
  else if a = 0 then s else Real.sinh (Real.sqrt (-a)*s) / Real.sqrt (-a)

/-- Initial conditions in all three regimes. -/
theorem clock_zero (a : ℝ) : cosine a 0 = 1 ∧ sine a 0 = 0 := by
  simp [cosine,sine]

/-- The normalized scalar oscillator equations hold for all
real times, even when the interaction potential is indefinite. -/
theorem clock_derivative (a s : ℝ) :
    HasDerivAt (sine a) (cosine a s) s ∧
    HasDerivAt (cosine a) (-a * sine a s) s := by
  unfold sine cosine
  rcases lt_trichotomy 0 a with ha|ha|ha
  · have hp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have he := Real.sq_sqrt ha.le
    have hd : HasDerivAt (fun u => Real.sqrt a*u) (Real.sqrt a) s := by
      simpa using (hasDerivAt_id' s).const_mul (Real.sqrt a)
    simp only [ha,ite_true]
    constructor
    · convert ((Real.hasDerivAt_sin _).comp s hd).div_const (Real.sqrt a) using 1
      · rfl
      field_simp
    convert (Real.hasDerivAt_cos _).comp s hd using 1
    · rfl
    field_simp
    rw [he]
  · subst a
    simpa using And.intro (hasDerivAt_id' s) (hasDerivAt_const s (1:ℝ))
  have hp : 0 < Real.sqrt (-a) := Real.sqrt_pos.mpr (by linarith)
  have he := Real.sq_sqrt (show 0 ≤ -a by linarith)
  have hd : HasDerivAt (fun u => Real.sqrt (-a)*u) (Real.sqrt (-a)) s := by
    simpa using (hasDerivAt_id' s).const_mul (Real.sqrt (-a))
  simp only [ite_eq_right ha.not_gt,ite_eq_right ha.ne]
  constructor
  · convert ((Real.hasDerivAt_sinh _).comp s hd).div_const (Real.sqrt (-a)) using 1
    · rfl
    field_simp
  convert (Real.hasDerivAt_cosh _).comp s hd using 1
  · rfl
  field_simp
  rw [he,neg_mul]

/-- Conservation of the normalized scalar oscillator energy. -/
theorem clock_identity (a s : ℝ) : cosine a s ^ 2 + a * sine a s ^ 2 = 1 := by
  let F := fun u => cosine a u ^ 2 + a * sine a u ^ 2
  have h (u : ℝ) : HasDerivAt F 0 u := by
    obtain ⟨hv,hc⟩ := clock_derivative a u
    convert! (hc.pow 2).add ((hv.pow 2).const_mul a) using 1
    norm_num
    ring
  have he := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) s 0
  simpa [F,(clock_zero a).1,(clock_zero a).2] using he

/-- A single interval works for all a ≤ 3, without any lower
bound on a or any restriction on the number of modes. -/
theorem clock_positive {a s : ℝ} (ha : a ≤ 3) (hs : |s| ≤ 1/2) : 0 < cosine a s := by
  unfold cosine
  split
  · apply Real.cos_pos_of_mem_Ioo
    have h : Real.sqrt a ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    have hh : |Real.sqrt a*s| < Real.pi/2 := by
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul h hs (abs_nonneg _) (by norm_num)).trans_lt
        (by linarith [Real.pi_gt_three])
    exact abs_lt.mp hh
  split
  · exact zero_lt_one
  exact Real.cosh_pos _

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
