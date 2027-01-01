/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Strict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial cost of changing the reference amplitude at one layer
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

/-- The physical size is at least two throughout the regular regime. -/
theorem Regular.two (h : Regular n s) : 2 ≤ N n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast h.size
  unfold N;linarith only [hh]

/-- Each transverse edge coefficient is at least the inverse size before
multiplication by the square root of the layer count. -/
theorem Regular.drive (h : Regular n s) : 1 ≤ N n*BushGap.drive s := by
  unfold BushGap.drive
  linarith only [h.field]

/-- The unscaled root edge is at least one in this regime. -/
theorem Regular.root (h : Regular n s) : 1 ≤ rootHop n s := by
  rw [rootHop,mul_comm];exact h.drive

/-- The longitudinal argument stays between minus one and one. -/
theorem argument_bound (hi : i ≤ n) : |argument n i| ≤ 1 := by
  apply le_of_mul_le_mul_left _ (size_pos n)
  rw [← abs_of_pos (size_pos n),← abs_mul,argument_eq,abs_of_pos (size_pos n),mul_one,N]
  have hh : (i:ℝ) ≤ n := by exact_mod_cast hi
  exact abs_le.mpr ⟨by linarith only [hh,Nat.cast_nonneg (α := ℝ) n],
    by linarith only [Nat.cast_nonneg (α := ℝ) i]⟩

/-- A uniform upper bound for the local splitting. -/
theorem radial_bound (hs : s ∈ Set.Ico (0:ℝ) 1) (hu : |u| ≤ 1) : radial s u ≤ 1 := by
  have he := radial_increment hs.2 0 u
  have ht : radial s 0 = 1-s := by
    rw [radial,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,sqrt_sq
      (sub_nonneg.mpr hs.2.le)]
  rw [ht,sub_zero,abs_mul,abs_of_nonneg hs.1] at he
  linarith only [he,mul_le_of_le_one_right hs.1 hu]

/-- The moving amplitude and its reciprocal each cost at most one factor of size. -/
theorem Regular.axis (h : Regular n s) (hi : i ≤ n) (b : Fin 2) :
    Critical.axis n i s b ≤ N n ∧ 1 ≤ N n*Critical.axis n i s b := by
  have hp := size_pos n
  have hc := sub_pos.mpr h.time.2
  have hh := h.two
  by_cases hb : b = 0
  · rw [Critical.axis,ite_eq_left hb]
    have hd := radial_bound h.time (argument_bound hi)
    have hv := (radial_strict h.time.2 (argument n i)).le.trans hd
    have ht := ratio_pos h.time.2 (argument n i)
    constructor
    · rw [ratio,div_le_iff₀ hc]
      linarith only [hd,(abs_le.mp hv).1,h.field]
    have he := congrArg (fun z => N n*z) (ratio_identity h.time.2 (argument n i))
    have hl : radial s (argument n i)+s*argument n i ≤ 2 := by
      linarith only [hd,(abs_le.mp hv).2]
    linarith only [he,h.field,mul_le_mul_of_nonneg_right hl (mul_pos hp ht).le]
  rw [Critical.axis,ite_eq_right hb,mul_one]
  exact ⟨by linarith only [hh],by linarith only [hh]⟩

/-- The physical and transformed amplitudes are comparable in both directions. -/
theorem Band.compare (h : Band n s X) (hi : i ≤ n) (b : Fin 2) :
    X b i ≤ N n*amplitude n s X b i ∧ amplitude n s X b i ≤ N n*X b i := by
  obtain ⟨hu,hl⟩ := h.path.axis hi b
  have he := recover n i h.path.time.2 X b
  have hp := (h.positive b i).le
  exact ⟨he.symm.trans_le (mul_le_mul_of_nonneg_right hu hp),
    by linarith only [mul_le_mul_of_nonneg_right hl hp,congrArg (fun a => N n*a) he]⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
