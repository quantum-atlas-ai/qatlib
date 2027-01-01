/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.FullWindow
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Timing by the actual lowest energy gap

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open CubicSpectrum
variable {n : ℕ} {v w : JohnsonVertex n 3} {γ x y a b : ℝ} {ψ φ : Vec n 3}

/-- Any two pairs certified by the full-space definition coincide. -/
theorem unique {c d : ℝ} (h : lowest w γ a b) (j : lowest w γ c d) :
    a = c ∧ b = d := by
  have h₁ := j.2.2.2.2.1 a (h.1.trans h.2.1) h.2.2.1
  have h₂ := j.2.2.2.2.1 b h.2.1 h.2.2.2.1
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact False.elim (h.1.ne (h₁.trans h₂.symm))
  · exact ⟨h₁,h₂⟩
  · exact False.elim (by linarith [h.1,j.1])
  · exact False.elim (h.1.ne (h₁.trans h₂.symm))

/-- A relative bound converting the absolute gap remainder into a
dimensionless timing error. -/
theorem relative (hn : 400 ≤ n) (h : lowest w (gammaC n) a b) :
    |(b-a)/SearchTime.reportedGap n-1| ≤ 80/(n:ℝ) := by
  obtain ⟨c,d,hg,he⟩ := physical_gap hn w
  obtain ⟨rfl,rfl⟩ := unique h hg
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs := SearchTime.reportedGap_pos hp
  have ht : 1 ≤ Real.sqrt 6 := Real.one_le_sqrt.mpr (by norm_num)
  rw [div_sub_one hs.ne',abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine le_trans he.2.2.le ?_
  rw [SearchTime.reportedGap]
  field_simp
  linarith

/-- The sequence uses the true two lowest graph eigenvalues, at a mark
that may vary with the size. -/
def gapTimes (t : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (w : JohnsonVertex n 3) (a b : ℝ),
    lowest w (gammaC n) a b ∧ t n = Real.pi/(b-a)

/-- True gap times exist along the entire large-size tail. -/
theorem gap_times_exist : ∃ t, gapTimes t := by
  have h (n : ℕ) : ∃ s : ℝ, 400 ≤ n → ∃ (w : JohnsonVertex n 3) (a b : ℝ),
      lowest w (gammaC n) a b ∧ s = Real.pi/(b-a) := by
    by_cases hn : 400 ≤ n
    · obtain ⟨w⟩ := (connected (k:=3) (n:=n) (by omega)).nonempty
      obtain ⟨a,b,hl,_⟩ := physical_gap hn w
      exact ⟨_,fun _ => ⟨w,a,b,hl,rfl⟩⟩
    exact ⟨0,fun e => (hn e).elim⟩
  choose t ht using h
  exact ⟨t,(eventually_ge_atTop 400).mono ht⟩

/-- The exact inverse gap gives the same leading time as the
square root of the actual number of vertices. -/
theorem gap_scale {t : ℕ → ℝ} (ht : gapTimes t) :
    Tendsto (fun n => t n / clock n) atTop (𝓝 1) := by
  have h : Tendsto (fun n => nominal n/t n) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (tendsto_natCast_atTop_atTop.const_div_atTop (80:ℝ))
    filter_upwards [ht,eventually_ge_atTop 400] with n hh hn
    obtain ⟨w,a,b,hl,he⟩ := hh
    rw [Real.norm_eq_abs,he,nominal,div_div_div_cancel_left' _ _ Real.pi_ne_zero]
    exact relative hn hl
  have h' := nominal_scale.div h (by norm_num)
  rw [div_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hpos : 0 < nominal n := div_pos Real.pi_pos
    (SearchTime.reportedGap_pos (by exact_mod_cast (by omega : 0 < n)))
  exact div_div_div_cancel_left' _ _ hpos.ne'

/-- Measurement at π divided by the true graph gap is asymptotically
successful, including all the other modes in the evolution. -/
theorem timed {p t : ℕ → ℝ} (h : samples p (fun n => gammaC n) t) (ht : gapTimes t) :
    Tendsto p atTop (𝓝 1) := robust h matched (gap_scale ht)

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
