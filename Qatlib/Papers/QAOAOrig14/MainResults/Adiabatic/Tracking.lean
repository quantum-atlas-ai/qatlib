/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Line
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Extension
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Residual

@[expose] public section

/-!
# Following the maximum of a Hamiltonian path

The input of a second run can be the output of a first run. The input
residual may depend on runtime and must tend to zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

variable [CompleteSpace E] {A B : E →L[ℂ] E}

/-- Unit kets with vanishing residual at the top eigenvalue. -/
def Tracks (A : E →L[ℂ] E) (x : ℝ → E) : Prop :=
  (∀ τ, ‖x τ‖ = 1) ∧
    Tendsto (fun τ => ‖shifted A (peak A) (x τ)‖) atTop (𝓝 0)

variable {x : ℝ → E}

/-- A single maximizing ket supplies an exact initial condition. -/
theorem tracks_constant (ha : IsSelfAdjoint A) {v : E} (hv : ‖v‖ = 1)
    (he : energy A v = peak A) : Tracks A (fun _ => v) := by
  refine ⟨fun _ => hv,?_⟩
  have hz : shifted A (peak A) v = 0 := by
    simp only [shifted,sub_apply,smul_apply,
      one_apply_eq_self,peak_eigen ha hv he,Complex.coe_smul,sub_self]
  simpa only [hz,norm_zero] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℝ)))

omit [FiniteDimensional ℂ E] [Nontrivial E] [CompleteSpace E] in
/-- The energy error is at most the norm of the eigenvector residual. -/
theorem energy_residual (A : E →L[ℂ] E) (r : ℝ) {v : E} (hv : ‖v‖ = 1) :
    |energy A v - r| ≤ ‖shifted A r v‖ := by
  have hd : energy A v - r = (⟪shifted A r v,v⟫_ℂ).re := by
    rw [energy,shifted,sub_apply,smul_apply,
      one_apply_eq_self,inner_sub_left,← Complex.coe_smul,inner_smul_left,
      inner_self_eq_norm_sq_to_K,hv]
    simp
  rw [hd]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [hv,mul_one]))

omit [FiniteDimensional ℂ E] [Nontrivial E] [CompleteSpace E] in
/-- Approximate top eigenkets approach the maximum in expectation. -/
theorem Tracks.limit (h : Tracks A x) :
    Tendsto (fun τ => energy A (x τ)) atTop (𝓝 (peak A)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun τ => energy_residual _ _ (h.1 τ)) h.2

/-- Tracking propagates along every closed simple portion of the linear schedule. -/
theorem Tracks.segment (h : Tracks A x) (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    {a : ℝ} (ht : 0 < a) (hs : ∀ t ∈ Icc 0 a, SimpleTop (line A B t)) :
    Tracks (line A B a) (fun τ => U (line A B) τ a (x τ)) := by
  have hc := smooth_line A B
  have hh := line_self ha hb
  obtain ⟨Q,he,hp⟩ := branch_on _ hc hh ht hs
  have h0 := (he (left_mem_Icc.mpr ht.le)).trans (endpoints A B).1
  have h₀ : Tendsto (fun τ => ‖shifted (Q.H 0) (Q.energy 0) (x τ)‖) atTop (𝓝 0) := by
    rw [hp,h0]
    exact h.2
  refine ⟨fun τ => (state_norm hc.continuous hh τ (x τ) a).trans (h.1 τ),?_⟩
  have hf := residual_transport Q hc.continuous hh ht he h.1 h₀
  rw [hp,he (right_mem_Icc.mpr ht.le)] at hf
  exact hf

/-- If the final extremum is also simple, the output can seed a further run. -/
theorem Tracks.full (h : Tracks A x) (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hs : ∀ t ∈ Icc 0 1, SimpleTop (line A B t)) :
    Tracks B (fun τ => U (line A B) τ 1 (x τ)) := by
  simpa only [(endpoints A B).2] using h.segment ha hb zero_lt_one hs

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
