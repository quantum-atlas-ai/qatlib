/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatDecay
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The well at weight zero

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- The empty string wins at zero field. -/
theorem initial (hn : 0 < n) (ht : 0 ≤ t) (l : Fin (n+1)) (hl : 0 < l.val) :
    0 ∈ side t (tilt l) := by
  obtain ⟨v,hv,he,_⟩ := separated (hermitian n 0) (by rw [Fintype.card_fin];omega)
  have h := coordinate he l
  rw [zero_mul] at h
  have hp : 0 < cost n l.val-mean v (chain n 0) := by
    linarith only [optimum hn hl,energy_nonpos hv]
  have hz := (mul_eq_zero.mp h).resolve_left hp.ne'
  refine ⟨⟨le_rfl,ht⟩,v,hv,?_⟩
  rw [tilt,hz]
  nlinarith [sq_nonneg (v 0)]

/-- A ground vector dominated by its left peak cannot have energy below −1
if the field obeys the indicated smallness bound. -/
theorem left_energy (hn : 0 < n) {l : Fin (n+1)} (hl : notch n = l.val) (hl' : 2 ≤ l.val)
    (ht : 0 ≤ t) (hr : 2*t ≤ n*r) (hb : r < 1) (hc : t*√(n:ℝ)*r ≤ 1)
    (hv : Ground (chain n t) v) (he : chain n t *ᵥ v = mean v (chain n t) • v)
    (h : |v l| ≤ |v 0|) : -1 ≤ mean v (chain n t) := by
  have hp := peak hn hl ht hr hb hv he h
  have hz : 0 < |v 0| := by
    have hz' : v 0 ≠ 0 := by
      intro hx
      have := peak_weight hv hp
      simp [hx] at this
      linarith only [this]
    exact abs_pos.mpr hz'
  have hu := contract hn ht hr he (energy_nonpos hv)
    (⟨1,by omega⟩ : Fin (n+1)) (by simp) (by dsimp;omega)
    (abs_nonneg (v 0)) (fun i _ => hp i)
  have hw := congrArg abs (coordinate he 0)
  have ha : 0 ≤ -mean v (chain n t) := neg_nonneg.mpr (energy_nonpos hv)
  rw [Fin.val_zero,cost_zero,zero_sub,endpoint_spin hn,← mul_assoc t,abs_mul,
    abs_of_nonneg ha,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t*√(n:ℝ))] at hw
  have hu' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ t*√(n:ℝ))
  have hh := mul_le_mul_of_nonneg_right hc hz.le
  apply le_of_mul_le_mul_right _ hz
  linarith only [hw,hu',hh]

/-- A trial strictly below −1 puts the right well ahead in squared amplitude. -/
theorem terminal (hn : 0 < n) {l : Fin (n+1)} (hl : notch n = l.val) (hl' : 2 ≤ l.val)
    (ht : 0 ≤ t) (hr : 2*t ≤ n*r) (hb : r < 1) (hc : t*√(n:ℝ)*r ≤ 1)
    (low : ∀ v, Ground (chain n t) v → mean v (chain n t) < -1) :
    t ∈ side t (-tilt l) := by
  obtain ⟨v,hv,he,_⟩ := separated (hermitian n t) (by rw [Fintype.card_fin];omega)
  refine ⟨⟨ht,le_rfl⟩,v,hv,neg_nonpos.mpr (sub_nonneg.mpr ?_)⟩
  have ha : |v 0| < |v l| := lt_of_not_ge fun h =>
    (low v hv).not_ge (left_energy hn hl hl' ht hr hb hc hv he h)
  simpa using pow_le_pow_left₀ (abs_nonneg _) ha.le 2

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
