/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabaticFail05.MainResults.Evolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A scalar comparison for squared distances that may vanish

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

/-- A derivative bound for the squared length gives a Lipschitz upper bound
for its square root. Regularization avoids dividing by zero at a contact. -/
theorem growth {g u : ℝ → ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hc : ContinuousOn g (Icc a b)) (hp : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt g (u t) t)
    (h : ∀ t ∈ Ioo a b, u t ≤ 2 * Real.sqrt (g t) * d) :
    Real.sqrt (g b) ≤ Real.sqrt (g a) + (b-a)*d := by
  rcases hab.eq_or_lt with e|hlt
  · simp [e]
  apply le_of_forall_pos_le_add
  intro δ hδ
  let w (t : ℝ) := Real.sqrt (g t + δ^2)
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < g t + δ^2 :=
    add_pos_of_nonneg_of_pos (hp _ ht) (sq_pos_of_pos hδ)
  have hw : ContinuousOn w (Icc a b) := (hc.add continuousOn_const).sqrt
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt w (u t / (2 * w t)) t := by
    exact ((hv t ht).add_const _).sqrt (hpos t (Ioo_subset_Icc_self ht)).ne'
  obtain ⟨c,ch,he⟩ := exists_hasDerivAt_eq_slope w _ hlt hw hder
  have hl : w b ≤ w a + (b-a)*d := by
    have hn : 0 < w c := Real.sqrt_pos.mpr (hpos c (Ioo_subset_Icc_self ch))
    have hx : u c / (2*w c) ≤ d := by
      rw [div_le_iff₀ (by positivity : 0 < 2*w c)]
      have hq : Real.sqrt (g c) ≤ w c := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      nlinarith only [h c ch, mul_le_mul_of_nonneg_right hq hd]
    rw [he, div_le_iff₀ (sub_pos.mpr hlt)] at hx
    linarith
  have hu : w a ≤ Real.sqrt (g a) + δ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (hp _ (left_mem_Icc.mpr hab)), Real.sqrt_nonneg (g a)]
  have hb : Real.sqrt (g b) ≤ w b := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
