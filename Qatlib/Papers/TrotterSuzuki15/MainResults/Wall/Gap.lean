/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Peaks
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An inverse-width lower bound for every successful signed product
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}

/-- Uniform separation from all translations before normalization.
An arbitrary global phase on the target is admitted. -/
theorem unscaled_gap (hd : 0 < δ) (hb : δ ≤ 1) {c : ℂ} (hc : ‖c‖ = 1) (s : ℝ) :
    2/5 ≤ ‖c • evolve id contDiff_id clock (both hd hb).val - translation s (both hd hb).val‖ := by
  have h₀ : ‖c*center (-1)‖ = 1 := by
    simp [center,hc,Complex.norm_exp]
  have h := ideal_gap hd hb _ h₀ s
  rw [mul_smul,← sub_add_sub_cancel _ (c • evolve id contDiff_id clock (both hd hb).val)] at h
  have ht := h.trans (norm_add_le _ _)
  rw [← smul_sub,norm_smul,hc,one_mul,norm_sub_rev (center _ • contrast hd)] at ht
  linarith only [ht,two_error hd hb]

/-- The chosen ambient input, normalized in the completed norm. -/
def inputState (hd : 0 < δ) (hb : δ ≤ 1) : Ambient := (initial hd hb).val

/-- The ambient state has norm one. -/
theorem state_norm (hd : 0 < δ) (hb : δ ≤ 1) : ‖inputState hd hb‖ = 1 := by
  rw [inputState,Completion.norm_coe,initial_norm]

/-- The normalized exact state remains separated by at least
one fifth from every translated input even up to global phase. -/
theorem separation (hd : 0 < δ) (hb : δ ≤ 1) {c : ℂ} (hc : ‖c‖ = 1) (s : ℝ) :
    1/5 ≤ dist (c • target clock (inputState hd hb)) (right s (inputState hd hb)) := by
  have hn := zero_lt_one.trans_le (both_norm hd hb).1
  have hh := unscaled_gap hd hb hc s
  rw [dist_eq_norm,target,right,inputState,extend_coe,extend_coe,← Completion.coe_smul,
    ← Completion.coe_sub,Completion.norm_coe,initial_eq,map_smul,map_smul,smul_comm c,
    ← smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,
    inv_mul_eq_div,le_div_iff₀ hn]
  linarith only [hh,(both_norm hd hb).2]

/-- A successful list must spend a positive amount of total
gauge deviation. For any tolerance up to 1/16 this forces at
least 1/(8δ) physical exponentials, even up to global phase. -/
theorem necessary (hd : 0 < δ) (hb : δ ≤ 1) (xs : List (Gate Ambient))
    (hw : ∀ G ∈ xs, Factor hd G) {c : ℂ} (hc : ‖c‖ = 1)
    (he : ‖c • target clock (inputState hd hb) - product xs (inputState hd hb)‖ ≤ 1/16) :
    1/8 ≤ (xs.length:ℝ)*δ := by
  obtain ⟨s,hs⟩ := close_product hd xs hw
  have hz := hs (inputState hd hb)
  rw [state_norm,mul_one] at hz
  rw [← dist_eq_norm] at he
  have hl := (separation hd hb hc s).trans (dist_triangle _ (product xs (inputState hd hb)) _)
  linarith only [hl,hz,he]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
