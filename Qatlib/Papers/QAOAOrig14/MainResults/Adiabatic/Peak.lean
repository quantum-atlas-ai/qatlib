/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section

/-!
# Variational top energy for the adiabatic path

Sections VI and VII of arXiv:1411.4028v1 use the upper spectral edge.
Work on the unit sphere so that attained maximal energy, continuity,
and the eigenvector property can all be used independently.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

/-- Real expectation in a ket, without dividing by its squared norm. -/
def energy (A : E →L[ℂ] E) (x : E) := (⟪A x,x⟫_ℂ).re

/-- The maximal energy on the unit sphere. -/
def peak (A : E →L[ℂ] E) := sSup (energy A '' sphere 0 1)

variable {A B : E →L[ℂ] E} {x : E}

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- The energy is jointly continuous in the generator and ket. -/
theorem energy_continuous : Continuous (fun y : (E →L[ℂ] E) × E => energy y.1 y.2) :=
  Complex.continuous_re.comp ((continuous_fst.clm_apply continuous_snd).inner continuous_snd)

/-- A unit eigenstate at the upper edge will be obtained by maximizing
this continuous function on a compact sphere. -/
theorem peak_isGreatest (A : E →L[ℂ] E) :
    IsGreatest (energy A '' sphere 0 1) (peak A) := by
  have := FiniteDimensional.proper_rclike ℂ E
  obtain ⟨x,hx,h⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) A.reApplyInnerSelf_continuous.continuousOn
  have hm : IsGreatest (energy A '' sphere 0 1) (energy A x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact h hy
  rw [peak,hm.csSup_eq]
  exact hm

/-- Every normalized expectation is bounded by the upper spectral edge. -/
theorem energy_le (A : E →L[ℂ] E) (hx : ‖x‖ = 1) : energy A x ≤ peak A :=
  (peak_isGreatest A).2 ⟨x,by simpa using hx,rfl⟩

/-- The maximizing ket can be selected separately at every parameter. -/
theorem peak_witness (A : E →L[ℂ] E) :
    ∃ x, ‖x‖ = 1 ∧ energy A x = peak A := by
  obtain ⟨x,hx,h⟩ := (peak_isGreatest A).1
  exact ⟨x,by simpa using hx,h⟩

/-- Every maximizing unit ket is a top eigenvector. -/
theorem peak_eigen [CompleteSpace E] (ha : IsSelfAdjoint A) (hx : ‖x‖ = 1) (he : energy A x = peak A) :
    A x = (peak A : ℂ) • x := by
  have h : IsMaxOn A.reApplyInnerSelf (sphere 0 ‖x‖) x := by
    rw [hx]
    intro y hy
    exact (energy_le A (x := y) (by simpa using hy)).trans_eq he.symm
  have hh := ha.eq_smul_self_of_isLocalExtrOn (Or.inr h.isLocalMaxOn)
  have hh' : A.rayleighQuotient x = peak A := by
    rw [ContinuousLinearMap.rayleighQuotient,hx,one_pow,div_one]
    exact he
  rw [hh'] at hh
  exact hh

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- Evaluate the real expectation on a normalized eigenstate. -/
theorem energy_eq {r : ℝ} (hx : ‖x‖ = 1) (he : A x = (r:ℂ) • x) :
    energy A x = r := by
  rw [energy,he,inner_smul_left,inner_self_eq_norm_sq_to_K,hx]
  simp

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
