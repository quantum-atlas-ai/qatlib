/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.MixedStateChannels
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState

@[expose] public section

/-!
# Finite mixtures of conjugation maps

This module defines `ChannelMixture` as a finite probability-weighted sum of conjugations. It
proves linearity and shows that unitary branches preserve trace and map density operators to
density operators, following the standard mixed-unitary channel construction in [Watrous2018].

## Main statements

* `channelMixture_add` and `channelMixture_smul`: linearity in the matrix input.
* `trace_channelMixture`: trace preservation for unitary branches.
* `channelMixture_maps_density`: preservation of density operators.

## References

* [Watrous, 2018][Watrous2018]
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Concepts.ReferenceError.RefTraceError

open scoped ComplexOrder
open Matrix

/-- The finite probability-weighted sum of conjugations `ρ ↦ U j*ρ*(U j)ᴴ`. -/
noncomputable def ChannelMixture {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    [DecidableEq I] (d : FinDist J) (U : J → Matrix I I ℂ) : Matrix I I ℂ → Matrix I I ℂ :=
  fun ρ => ∑ j, (d.prob j : ℂ) • (U j * ρ * (U j)ᴴ)

/-- Each entry of a conjugation mixture is the corresponding probability-weighted sum of branch
entries. -/
theorem channelMixture_apply {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    [DecidableEq I] (d : FinDist J) (U : J → Matrix I I ℂ) (ρ : Matrix I I ℂ) (a b : I) :
    ChannelMixture d U ρ a b = ∑ j, (d.prob j : ℂ) * (U j * ρ * (U j)ᴴ) a b := by
  simp only [ChannelMixture, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- A conjugation mixture preserves addition of input matrices. -/
theorem channelMixture_add {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    [DecidableEq I] (d : FinDist J) (U : J → Matrix I I ℂ) (ρ σ : Matrix I I ℂ) :
    ChannelMixture d U (ρ + σ) = ChannelMixture d U ρ + ChannelMixture d U σ := by
  show ∑ j, (d.prob j : ℂ) • (U j * (ρ + σ) * (U j)ᴴ)
      = (∑ j, (d.prob j : ℂ) • (U j * ρ * (U j)ᴴ))
        + ∑ j, (d.prob j : ℂ) • (U j * σ * (U j)ᴴ)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.mul_add, Matrix.add_mul, smul_add]

/-- A conjugation mixture preserves complex scalar multiplication of the input. -/
theorem channelMixture_smul {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    [DecidableEq I] (d : FinDist J) (U : J → Matrix I I ℂ) (c : ℂ) (ρ : Matrix I I ℂ) :
    ChannelMixture d U (c • ρ) = c • ChannelMixture d U ρ := by
  show ∑ j, (d.prob j : ℂ) • (U j * (c • ρ) * (U j)ᴴ)
      = c • ∑ j, (d.prob j : ℂ) • (U j * ρ * (U j)ᴴ)
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_smul_comm, smul_mul_assoc, smul_comm]

/-- A probability mixture of unitary conjugations preserves matrix trace. -/
theorem trace_channelMixture {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}
    (d : FinDist J) (U : J → Matrix (Fin D) (Fin D) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin D) ℂ) (ρ : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.trace (ChannelMixture d U ρ) = Matrix.trace ρ := by
  have hU' : ∀ j, (U j)ᴴ * U j = 1 := fun j => by
    have h := (Matrix.mem_unitaryGroup_iff').mp (hU j)
    rwa [Matrix.star_eq_conjTranspose] at h
  have htr : ∀ j, Matrix.trace (U j * ρ * (U j)ᴴ) = Matrix.trace ρ := fun j => by
    calc Matrix.trace (U j * ρ * (U j)ᴴ)
        = Matrix.trace ((U j)ᴴ * (U j * ρ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((U j)ᴴ * U j) * ρ) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ρ := by rw [hU' j, Matrix.one_mul]
  calc Matrix.trace (ChannelMixture d U ρ)
      = ∑ j, (d.prob j : ℂ) * Matrix.trace (U j * ρ * (U j)ᴴ) := by
        show Matrix.trace (∑ j, (d.prob j : ℂ) • (U j * ρ * (U j)ᴴ)) = _
        rw [Matrix.trace_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.trace_smul, smul_eq_mul]
    _ = ∑ j, (d.prob j : ℂ) * Matrix.trace ρ :=
        Finset.sum_congr rfl fun j _ => by rw [htr j]
    _ = (∑ j, (d.prob j : ℂ)) * Matrix.trace ρ := (Finset.sum_mul _ _ _).symm
    _ = Matrix.trace ρ := by
        rw [← Complex.ofReal_sum, d.sum_one, Complex.ofReal_one, one_mul]

/-- A probability mixture of unitary conjugations maps density operators to density operators. -/
theorem channelMixture_maps_density {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}
    (d : FinDist J) (U : J → Matrix (Fin D) (Fin D) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin D) ℂ)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : IsDensityOperator ρ) :
    IsDensityOperator (ChannelMixture d U ρ) := by
  refine ⟨?_, ?_⟩
  · show (∑ j, (d.prob j : ℂ) • (U j * ρ * (U j)ᴴ)).PosSemidef
    refine Matrix.posSemidef_sum Finset.univ fun j _ => ?_
    exact Matrix.PosSemidef.smul (hρ.1.mul_mul_conjTranspose_same (U j))
      (RCLike.ofReal_nonneg.mpr (d.nonneg j))
  · rw [trace_channelMixture d U hU ρ]
    exact hρ.2

end Qatlib.Concepts.ReferenceError.RefTraceError
