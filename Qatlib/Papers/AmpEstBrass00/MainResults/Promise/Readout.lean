/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Promise.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Readout of the two-register promise algorithm
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Promise

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open BHMTTh16 zoo_amplitude_amplification_known_a_exact

variable {N t : ℕ}


def flat (hN : 0 < N) := prepare hN (initial hN)

theorem flat_norm (hN : 0 < N) : ‖flat hN‖ = 1 := by
  rw [flat,LinearIsometryEquiv.norm_map]
  exact (finEB N).orthonormal.1 _

/-- The marked projection of the uniform input has the advertised density. -/
theorem density (hN : 0 < N) (S : Finset (Fin N)) :
    ‖marked S (flat hN)‖^2 = (S.card:ℝ)/N := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i : Fin N, if i ∈ S then (N:ℝ)⁻¹ else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [projected]
      split
      · exact uniform_mass hN i
      · simp
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
        nsmul_eq_mul,div_eq_mul_inv]

theorem project_facts (hN : 0 < N) (S : Finset (Fin N)) :
    marked S (marked S (flat hN)) = marked S (flat hN) ∧
    inner ℂ (flat hN) (marked S (flat hN)) = (((S.card:ℝ)/N:ℝ):ℂ) := by
  have hp := projection (Submodule.span ℂ ((fun i => finEB N i) ''
    {i : Fin N | markLabels N S (i.val:ℤ)})).topologicalClosure _ (flat_norm hN)
  exact ⟨hp.1,hp.2.1.trans (congrArg Complex.ofReal (density hN S))⟩

/-- The basis label is measured without distinguishing its two auxiliary values. -/
def read (v : Register N × Register N) (i : Fin N) : ℝ :=
  ‖v.1 i‖^2 + ‖v.2 i‖^2

theorem read_total (v : Register N × Register N) :
    ∑ i : Fin N, read v i = ‖v.1‖^2 + ‖v.2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← sum_add_distrib]
  rfl

theorem read_marked (S : Finset (Fin N)) (v : Register N × Register N) :
    ∑ i ∈ S, read v i = ‖marked S v.1‖^2 + ‖marked S v.2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← sum_add_distrib]
  rw [← univ_inter S,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [projected]
  by_cases hi : i ∈ S <;> simp [hi,read]

theorem on_target (hN : 0 < N) (S : Finset (Fin N)) (z : ℂ) (i : Fin N) :
    read (0,z • marked S (flat hN)) i = if i ∈ S then ‖z‖^2 / N else 0 := by
  simp only [read,PiLp.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add,PiLp.smul_apply,projected]
  split
  · rw [norm_smul,mul_pow,flat,uniform_mass,div_eq_mul_inv]
  · simp

end Qatlib.Papers.AmpEstBrass00.MainResults.Promise
