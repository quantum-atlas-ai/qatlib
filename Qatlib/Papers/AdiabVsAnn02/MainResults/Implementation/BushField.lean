/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushSample
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coercivity and local approximation on a displaced spin grid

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

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
variable {D : Grid} {w : ℕ → ℝ}

/-- The comparison potential including the variational shift. -/
def shiftedSite (n : ℕ) (a : ℝ) (i : ℕ) := diagonal n a i+origin a

/-- The shifted quadratic form. -/
def positiveBench (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :=
  weighted n (shiftedSite n a) f+Hermite.kinetic n width f

/-- The reference shift changes the form by the shift times the mass. -/
theorem positive_eq (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    positiveBench n a f = bench n a f+origin a*mass₁ n f := by
  simp only [positiveBench,weighted,shiftedSite,add_mul,sum_add_distrib,bench,mass₁,mul_sum]
  ring

/-- The translated harmonic bound also controls the original, untranslated
coordinate used for cutting off the ends of the grid. -/
theorem translated_ge (ha : Band a) (hn : 1 ≤ n) (hi : i ≤ n) :
    location n width i^2+1 ≤ shiftedSite n a i := by
  have ht : 2 ≤ origin a := by simpa [quartic] using potential_bound a 0
  have hu := rest_bound ha (site n i)
  have he : site n i-pivot = location n width i := add_sub_cancel_right _ _
  rw [rest,he,div_pow,← mul_div_assoc,mul_div_right_comm] at hu
  have hh : 1 ≤ Hermite.slope width/2/width^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos width_pos)]
    have hh := slope_range.1
    unfold width at *
    linarith only [hh]
  rw [shiftedSite,diagonal]
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hh (sq_nonneg (location n width i)),
    mul_nonneg (slope_pos width_pos).le (error_nonneg hn hi)]

/-- The energy shift makes the form positive and controls the total mass. -/
theorem positive_bound (ha : Band a) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    mass₁ n f ≤ positiveBench n a f := by
  rw [positiveBench]
  apply le_add_of_le_of_nonneg _ (kinetic_nonneg width_pos _ _)
  refine sum_le_sum fun i hi => le_mul_of_one_le_left (sq_nonneg _) ?_
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans
    (translated_ge ha hn (Nat.le_of_lt_succ (mem_range.mp hi)))

/-- On every compact interval the finite field approximates the translated
limiting potential at all nearby coordinates. -/
theorem shifted_uniform (hU : (U : Filter ℕ) ≤ atTop) (a R : ℝ)
    (he : 0 < ε) (hy : Tendsto Y U (𝓝 0)) :
    ∀ᶠ n in U, ∀ i, i ≤ n → |location n width i| ≤ R →
      ∀ y, |y-location n width i| ≤ Y n →
        |shiftedSite n a i-(Oscillator.potential (time a) (y+pivot)+shiftBy (time a))| ≤ ε := by
  apply ActionRate.all_choices
  intro I
  by_cases hi : ∀ᶠ n in U, I n ≤ n ∧ |location n width (I n)| ≤ R
  · obtain ⟨x,_,hx⟩ := ActionRate.compact_limit (hi.mono fun _ h => abs_le.mp h.2)
    have hh : ∀ᶠ n in U, ∀ y, |y-location n width (I n)| ≤ Y n →
        |diagonal n a (I n)-quartic a (y+pivot)| ≤ ε := by
      apply ActionRate.all_choices
      intro Z
      by_cases hz : ∀ᶠ n in U, |Z n-location n width (I n)| ≤ Y n
      · have hv := (goes_zero hy hz).add hx
        rw [zero_add] at hv
        have hq : Tendsto Z U (𝓝 x) :=
          hv.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)
        have hc : Continuous (fun x => quartic a (x+pivot)) := by unfold quartic;fun_prop
        have ht := (error_zero hU width_pos (hi.mono fun _ h => h.1) hx).const_mul
          (Hermite.slope width)
        have hu := (((hc.tendsto x).comp hx).add ht).sub ((hc.tendsto x).comp hq)
        rw [mul_zero,add_zero,sub_self] at hu
        have hl := hu.abs
        rw [abs_zero] at hl
        exact (hl.eventually (gt_mem_nhds he)).mono fun _ h _ => h.le
      exact (Ultrafilter.eventually_not.mpr hz).mono fun _ h p => (h p).elim
    filter_upwards [hh] with n h _ _ y hz
    rw [← Hermite.shifted,shiftedSite,add_sub_add_right_eq_sub]
    exact h y hz
  exact (Ultrafilter.eventually_not.mpr hi).mono fun _ h p q => (h ⟨p,q⟩).elim

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
