/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Duration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform state tracking in the complete computational basis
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
open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T : ℝ} {p : ℕ}

/-- Replace a scalar multiple by a pure phase at twice the norm error. -/
theorem phase {u v : Sector n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {c : ℂ} (hε : ε < 1) (he : ‖u-c • v‖ ≤ ε) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ‖u-a • v‖ ≤ 2*ε := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp [hu] at he
    exact hε.not_ge he
  let a := c/(‖c‖:ℂ)
  have hp := norm_pos_iff.mpr hc
  have ha : ‖a‖ = 1 := by
    rw [show a = c/(‖c‖:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_self hp.ne']
  have hh := (abs_norm_sub_norm_le u (c • v)).trans he
  rw [hu,norm_smul,hv,mul_one,abs_sub_comm] at hh
  have hd : c-a = (↑(‖c‖-1):ℂ)*a := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
    exact congrArg (fun z => z-a) (mul_div_cancel₀ _
      (show (‖c‖:ℂ) ≠ 0 by exact_mod_cast hp.ne')).symm
  refine ⟨a,ha,(norm_sub_le_norm_sub_add_norm_sub u (c • v) (a • v)).trans ?_⟩
  rw [← sub_smul,hd,norm_smul,hv,mul_one,norm_mul,ha,mul_one,Complex.norm_real,
    Real.norm_eq_abs,two_mul]
  exact add_le_add he hh

/-- At the terminal time the complete matrix is exactly the diagonal clause cost. -/
theorem terminal_matrix (n : ℕ) :
    fullMatrix n 1 1 =
      Matrix.diagonal (fun z : FullSite n => clause n z.1 (hammingWeight z.2)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> by_cases he : i = j <;>
    simp [fullMatrix,blocks,WeightSector.full,WeightSector.diagonalCost,h,he]

/-- The exact sector minimizer expands to a full-space minimizer at every time. -/
theorem expands_ground (hs : s ∈ Set.Icc (0:ℝ) 1)
    {x : Site n → ℝ} (hx : Ground (bushHLam n 1 s) x) :
    Ground (fullMatrix n 1 s) (matrix n *ᵥ x) := by
  have he := expand_trial 1 s x
  refine ⟨he.1.trans hx.1,fun v hv => ?_⟩
  rw [he.2]
  rcases hs.2.eq_or_lt with h|h
  · subst s
    apply (hx.2 _ (finish_unit n)).trans
    rw [finish_energy,drive,sub_self,zero_div,zero_mul,terminal_matrix,mean_diag]
    exact sum_nonneg fun z _ => mul_nonneg (sq_nonneg _)
      (price_nonneg (z.1,WeightSector.index z.2))
  obtain ⟨y,hy,hf,ha⟩ := common_ground n zero_lt_one ⟨hs.1,h⟩
  exact (hx.2 y hy.1).trans (ha.symm.trans_le (hf.2 v hv))

/-- Polynomial time suffices for uniform tracking in the full bit space,
including the terminal point and allowing a global phase at every instant. -/
theorem tracking (hn : 1 ≤ n) (hp : 1/N n^p ≤ bushGap n) (hT : duration n p ≤ T) :
    Follows n 1 T (2/N n) := by
  have ht := (duration_pos n p).trans_le hT
  intro t h
  have hs : t/T ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg h.1 ht.le,(div_le_one ht).mpr h.2⟩
  obtain ⟨x,hx,c,hc⟩ := projected_line hs (run n 1 T (t/T))
  have he := leakage hn hp hT hs
  rw [hc,norm_sub_rev] at he
  have hv : 1/N n < 1 := (div_lt_one (size_pos n)).mpr
    (by unfold N; exact lt_add_of_pos_left 1 (by positivity))
  obtain ⟨a,ha,hh⟩ := phase (run_unit _ _ _ _) (ket_unit hx.1) hv he
  refine ⟨_,expands_ground hs hx,a,ha,?_⟩
  rw [elapsed,evolution_full,← expand_ket,← map_smul,← map_sub,expand_norm]
  simpa only [← mul_div_assoc,mul_one] using hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
