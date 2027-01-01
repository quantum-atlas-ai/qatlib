/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Error
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform tracking and high probability for all supercubic schedules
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

open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T c : ℝ}

/-- Every supercubic duration schedule has a vanishing leakage bound. -/
theorem vanishing_error (h : Tendsto (fun n => S n/N n^3) atTop atTop) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      0 < S n ∧ Data.cost (path n).g ‖(path n).B‖ ≤ E n*S n := by
  obtain ⟨c,_,hc⟩ := error_numerator
  refine ⟨fun n => c/(S n/N n^3),tendsto_const_nhds.div_atTop h,?_⟩
  filter_upwards [hc,h.eventually (eventually_gt_atTop 0)] with n hn hv
  have hp := size_pos n
  have ht : 0 < S n := (div_pos_iff_of_pos_right (pow_pos hp _)).mp hv
  exact ⟨ht,hn.trans_eq (by field_simp)⟩

/-- Every supercubic physical schedule follows the true full-bit ground
state with vanishing error and outputs the satisfying assignment with
probability approaching one. -/
theorem supercubic (h : Tendsto (fun n => S n/N n^3) atTop atTop) :
    (∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Follows n 1 (S n) (E n)) ∧
      Tendsto (fun n => success n (S n)) atTop (𝓝 1) := by
  obtain ⟨E,hE,he⟩ := vanishing_error h
  have ha := (he.and (hE.eventually (gt_mem_nhds zero_lt_one))).mono
    fun _ hh => tracks_and_reads hh.1.1 hh.2 hh.1.2
  have hh := hE.const_mul 2
  rw [mul_zero] at hh
  refine ⟨⟨_,hh,ha.mono fun _ e => e.1⟩,?_⟩
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub (hE.pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds
    (ha.mono fun _ e => e.2.1) (ha.mono fun _ e => e.2.2)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
