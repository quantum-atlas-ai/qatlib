/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.WalkColumns

@[expose] public section

/-!
# The prepared signal need not lie in a two-dimensional invariant plane

Three coordinates suffice to distinguish the prepared state and the
first two iterates of the literal walk. The conclusion concerns this
unflagged walk, not signal processing using adjoints or a unitary dilation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.WalkInput

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

private theorem interpolate (A B C : ℂ) (h : ∀ j, A + phase j * B + phase j ^ 2 * C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hz := h 0
  have hi := h 1
  have hm := h 2
  norm_num [phase,Complex.I_sq] at hz hi hm
  have hb : B = 0 := by
    apply (mul_eq_zero.mp (show (2 * Complex.I) * B = 0 by
      linear_combination hi - hm)).resolve_left (by simp)
  rw [hb] at hz hi
  exact ⟨by linear_combination (hz + hi) / 2,hb,by linear_combination (hz - hi) / 2⟩

private theorem unique (a b c d s r : ℂ) (hd : d ≠ 0)
    (h : ∀ j, a*d + b*(phase j*d-s) + c*(phase j*(phase j*d-s)-r) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨ha,hb,hc⟩ := interpolate (a*d-b*s-c*r) (b*d-c*s) (c*d)
    (fun j => by linear_combination h j)
  have h₃ := (mul_eq_zero.mp hc).resolve_right hd
  rw [h₃,zero_mul,sub_zero] at hb
  have h₂ := (mul_eq_zero.mp hb).resolve_right hd
  rw [h₃,h₂,zero_mul,zero_mul,sub_zero,sub_zero] at ha
  exact ⟨(mul_eq_zero.mp ha).resolve_right hd,h₂,h₃⟩

/-- The first three vectors in the orbit of the prepared eigenstate. -/
def orbit (τ : ℝ) : Fin 3 → QState Index :=
  ![prepared τ, raw τ *ᵥ prepared τ, raw τ *ᵥ (raw τ *ᵥ prepared τ)]

/-- Three consecutive iterates are linearly independent for the physical spin model. -/
theorem independent (τ : ℝ) : LinearIndependent ℂ (orbit τ) := by
  obtain ⟨d,hd,h₀⟩ := prepared_entries τ
  obtain ⟨s,h₁⟩ := raw_entries τ (prepared τ)
  obtain ⟨r,h₂⟩ := raw_entries τ (raw τ *ᵥ prepared τ)
  rw [Fintype.linearIndependent_iff]
  intro a h i
  rw [Fin.sum_univ_three] at h
  have he (j : Fin 3) : a 0*d + a 1*(phase j*d-s) + a 2*(phase j*(phase j*d-s)-r) = 0 := by
    have hv := congrFun h (.inl j,0,0)
    change a 0 * entry (prepared τ) j + a 1 * entry (raw τ *ᵥ prepared τ) j +
      a 2 * entry (raw τ *ᵥ (raw τ *ᵥ prepared τ)) j = 0 at hv
    rw [h₂, h₁, h₀] at hv
    exact hv
  obtain ⟨ha,hb,hc⟩ := unique _ _ _ _ _ _ hd he
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- Every invariant complex subspace containing the prepared input has dimension at least three. -/
theorem invariant_dimension (τ : ℝ) (P : Submodule ℂ (QState Index))
    (hp : prepared τ ∈ P) (hs : ∀ x ∈ P, raw τ *ᵥ x ∈ P) :
    3 ≤ Module.finrank ℂ P := by
  have hm (i : Fin 3) : orbit τ i ∈ P := by
    fin_cases i
    · exact hp
    · exact hs _ hp
    · exact hs _ (hs _ hp)
  let v : Fin 3 → P := fun i => ⟨orbit τ i, hm i⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp P.subtype (independent τ)
  simpa using hv.fintype_card_le_finrank

/-- This is precisely the unitary word with one SELECT and the prepared reflection. -/
theorem actual_word (τ : ℝ) :
    let P := prepareRegister (I := Pair) (coefficientPrepare (coefficients τ) (start 3 1))
    let F := prepareLift (I := Pair) (Qatlib.Foundations.PureStateMath.Ket (start 3 1))
    let w := walkWord P F
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = 1 ∧ adjointGateCount w = 3 ∧
      evaluate (selector τ) w = raw τ ∧ raw τ ∈ Matrix.unitaryGroup _ ℂ := by
  obtain ⟨hw,hq,hg,hu,he⟩ := walk (coefficients τ) (start 3 1) (branch system spin)
    (mass_positive τ) (branch_unitary system spin)
  rw [he] at hu
  exact ⟨hw,hq,hg,he,hu⟩

/-- On the normalized interior eigenbranch there is no invariant plane containing
the signal prepared from this particular valid list of unitaries. -/
theorem no_invariant_plane (τ : ℝ) :
    Normalized input ∧ Normalized (prepared τ) ∧ 0 < value τ ∧ value τ < 1 ∧
    ((coefficientMass (coefficients τ) : ℂ)⁻¹ • hamiltonian τ) *ᵥ input =
      (value τ : ℂ) • input ∧
    ¬ ∃ P : Submodule ℂ (QState Index), Module.finrank ℂ P ≤ 2 ∧
      prepared τ ∈ P ∧ ∀ x ∈ P, raw τ *ᵥ x ∈ P := by
  refine ⟨input_normalized,prepared_normalized τ,(interior τ).1,(interior τ).2,
    normalized_eigen τ,?_⟩
  rintro ⟨P,h,hp,hs⟩
  exact (by decide : ¬ 3 ≤ 2) ((invariant_dimension τ P hp hs).trans h)

end Qatlib.Papers.RepeatedLind23.MainResults.WalkInput
