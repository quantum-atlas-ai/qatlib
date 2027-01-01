/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Propagator

@[expose] public section

/-!
# Initial-value problem for an arbitrary Hilbert-space state

The solution of [ElgartHagedorn2012SwitchAdiab, (I.1)] is obtained by
applying the ordered evolution to the initial vector. Passing to the
adjoint evolution proves uniqueness and preserves the vector norm.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Evolution

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {H : ℝ → (E →L[ℂ] E)}

/-- The state reached at rescaled time s from v at zero, using physical duration τ. -/
def state (H : ℝ → (E →L[ℂ] E)) (τ : ℝ) (v : E) (s : ℝ) : E := U H τ s v

omit [CompleteSpace E] in
private theorem differentiate_action {F : ℝ → (E →L[ℂ] E)} {V : (E →L[ℂ] E)} {f : ℝ → E} {v : E} {s : ℝ}
    (hF : HasDerivAt F V s) (hf : HasDerivAt f v s) :
    HasDerivAt (fun t => F t (f t)) (V (f s) + F s v) s := by
  let ι := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  exact (ι.hasFDerivAt.comp_hasDerivAt s hF).clm_apply hf

/-- The ordered solution has initial state v at time zero. -/
theorem state_initial (hc : Continuous H) (τ : ℝ) (v : E) : state H τ v 0 = v := by
  rw [state, initial hc, one_apply_eq_self]

/-- Schrödinger's equation holds for all rescaled times with generator −iτH(s). -/
theorem state_derivative (hc : Continuous H) (τ : ℝ) (v : E) (s : ℝ) :
    HasDerivAt (state H τ v) ((-Complex.I * (τ : ℂ)) • H s (state H τ v s)) s := by
  have ht := differentiate_action (derivative hc τ s) (hasDerivAt_const s v)
  rw [map_zero, add_zero, mul_apply_eq_comp, generator, smul_apply] at ht
  exact ht

/-- Uniqueness in the full Hilbert space for a continuous self-adjoint H.
The trajectory need only satisfy the differential equation with its own initial value. -/
theorem determined (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) {τ : ℝ} {ψ : ℝ → E}
    (hψ : ∀ s, HasDerivAt ψ ((-Complex.I * (τ : ℂ)) • H s (ψ s)) s) (s : ℝ) :
    ψ s = state H τ (ψ 0) s := by
  let f (t : ℝ) := star (U H τ t) (ψ t)
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have ht := differentiate_action (derivative_adjoint hc hh τ t) (hψ t)
    rw [neg_apply, mul_apply_eq_comp, generator, smul_apply, neg_add_cancel] at ht
    exact ht
  have he := is_const_of_deriv_eq_zero
    (show Differentiable ℝ f from fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  change star (U H τ s) (ψ s) = star (U H τ 0) (ψ 0) at he
  rw [initial hc, star_one, one_apply_eq_self] at he
  rw [state, ← he, ← mul_apply_eq_comp, (unitary_U hc hh τ s).2, one_apply_eq_self]

/-- At every time the ordered solution preserves the initial Hilbert norm. -/
theorem state_norm (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s)) (τ : ℝ) (v : E) (s : ℝ) :
    ‖state H τ v s‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (unitary_U hc hh τ s) v

end Qatlib.Papers.SwitchAdiab12.MainResults.Evolution
