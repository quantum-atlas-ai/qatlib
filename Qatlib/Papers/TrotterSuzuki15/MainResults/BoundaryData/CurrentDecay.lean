/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Green
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The boundary term vanishes against every Schwartz test
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Escape
open scoped ComplexConjugate
variable {a s : ℝ}


/-- The outgoing wave has bounded amplitude after the
transition is complete. -/
theorem outgoing_bound (ha : 0 < a) (hs : 2 < s) : ‖outgoing a s‖ ≤ 1 := by
  rw [(outgoing_tail a hs).eq_of_nhds,amplitude _ (by linarith)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

/-- Its first derivative grows at most polynomially. This
suffices to test the boundary form against any Schwartz wave. -/
theorem derivative_bound (ha : 0 < a) (h : 4*a = (q:ℝ)) (hs : 2 < s) :
    ‖deriv (outgoing a) s‖ ≤ (a+1)*s^q := by
  have hp : 0 < s := by linarith
  have h₁ : 1 ≤ s := by linarith
  have hb := outgoing_bound ha hs
  have he := outgoing_tail a hs
  rw [he.deriv.eq_of_nhds,(carrier_deriv ha hp).deriv,norm_mul]
  rw [he.eq_of_nhds] at hb
  refine (mul_le_of_le_one_right (norm_nonneg _) hb).trans ?_
  unfold slope
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_neg,norm_inv,Complex.norm_I,one_mul,Complex.norm_real,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (by positivity),add_mul,one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha.le) ?_
  · exact (inv_le_one_of_one_le₀ h₁).trans (one_le_pow₀ h₁)
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le h₁ (show 2*a ≤ (q:ℝ) by linarith)

/-- At infinity a polynomially bounded multiplier times a
rapidly decaying scalar tends to zero, with one spare power. -/
theorem paired_decay {f g : ℝ → ℂ} (hC : 0 ≤ C)
    (hf : ∀ s > 2, ‖f s‖ ≤ C*s^q) {B : ℝ} (hg : ∀ s > 2, s^(q+1)*‖g s‖ ≤ B) :
    Tendsto (fun s => conj (f s)*g s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh : Tendsto (fun s : ℝ => (C*B)/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 2] with s hs
  have hp : 0 < s := by linarith
  rw [norm_mul,Complex.norm_conj,le_div_iff₀ hp]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hf s hs) (norm_nonneg _)) hp.le) ?_
  have hb := mul_le_mul_of_nonneg_left (hg s hs) hC
  rw [pow_succ] at hb
  exact (by ring : C*s^q*‖g s‖*s = C*(s^q*s*‖g s‖)).trans_le hb

/-- The boundary term against an arbitrary smooth rapidly
decreasing test vanishes at the infinite endpoint. -/
theorem current_zero (ha : 0 < a) (h : 4*a = (q:ℝ)) (g : SchwartzMap ℝ ℂ) :
    Tendsto (current (outgoing a) g) atTop (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := g.decay (q+1) 0
  obtain ⟨K,_,hk⟩ := g.decay 1 1
  have hi := paired_decay (q := q) (g := g) (B := B) (C := a+1) (by positivity)
    (fun _ hs => derivative_bound ha h hs) (by
      intro x hx
      simpa only [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (show 0 ≤ x by linarith)] using hb x)
  have hj := paired_decay (q := 0) (g := deriv g) (B := K) (C := 1) zero_le_one
    (f := outgoing a) (fun x hx => by rw [pow_zero,mul_one];exact outgoing_bound ha hx) (by
      intro x hx
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,
        Real.norm_of_nonneg (show 0 ≤ x by linarith)] using hk x)
  simpa only [sub_zero] using! hi.sub hj

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
