/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem16Quan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coordinate probabilities for the cardinality promise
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


abbrev Register (N : ℕ) := EuclideanSpace ℂ (Fin N)

def prepare (hN : 0 < N) :=
  unitaryEuclidean (QFTMatrix N) (qftMatrix_unitary hN)

def initial (hN : 0 < N) := finEB N ⟨0,hN⟩

def marked (S : Finset (Fin N)) :=
  ExactAmplification.goodProjection (finEB N) (fun i : Fin N => (i.val:ℤ)) (markLabels N S)

theorem basis (i : Fin N) : finEB N i = EuclideanSpace.single i (1:ℂ) := by
  exact (congrFun (OrthonormalBasis.coe_toHilbertBasis
    (EuclideanSpace.basisFun (Fin N) ℂ)) i).trans (by simp)

theorem label (S : Finset (Fin N)) (i : Fin N) :
    markLabels N S (i.val:ℤ) = true ↔ i ∈ S := by
  simp only [markLabels,decide_eq_true_eq,mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    have he : j = i := Fin.ext (by exact_mod_cast h)
    exact he ▸ hj
  · exact fun hi => ⟨i,hi,rfl⟩

theorem projected (S : Finset (Fin N)) (v : Register N) (i : Fin N) :
    marked S v i = if i ∈ S then v i else 0 := by
  let K := Submodule.span ℂ ((fun j => finEB N j) ''
    {j : Fin N | markLabels N S (j.val:ℤ)})
  change K.topologicalClosure.starProjection v i = _
  split
  · rename_i hi
    have hm : finEB N i ∈ K.topologicalClosure :=
      (Submodule.le_topologicalClosure _) (Submodule.subset_span
        ⟨i,(label S i).mpr hi,rfl⟩)
    have hz := (Submodule.mem_orthogonal _ _).mp
      (K.topologicalClosure.sub_starProjection_mem_orthogonal v) _ hm
    rw [basis,EuclideanSpace.inner_single_left] at hz
    symm
    simpa [sub_eq_zero] using hz
  · rename_i hi
    have hw : K.topologicalClosure.starProjection v ∈ K :=
      K.topologicalClosure_minimal le_rfl K.closed_of_finiteDimensional
        (K.topologicalClosure.starProjection_apply_mem v)
    have hz (w : Register N) (h : w ∈ K) : w i = 0 := by
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j,hj,rfl⟩ := hx
        have hne : i ≠ j := by
          rintro rfl
          exact hi ((label _ _).mp hj)
        simp [basis,hne]
      | zero => simp
      | add x y _ _ hx hy => simp [hx,hy]
      | smul a x _ hx => simp [hx]
    exact hz _ hw

theorem prepared (hN : 0 < N) (i : Fin N) :
    prepare hN (initial hN) i = ((sqrt (N:ℝ)):ℂ)⁻¹ := by
  have he : WithLp.ofLp (initial hN) = Ket (⟨0,hN⟩ : Fin N) := by
    rw [initial,basis,PiLp.ofLp_single]
    funext j
    simp [Ket,Pi.single_apply]
  rw [prepare,unitaryEuclidean_apply,he]
  exact congrFun (qftMatrix_ket_zero N hN) i

theorem uniform_mass (hN : 0 < N) (i : Fin N) :
    ‖prepare hN (initial hN) i‖^2 = (N:ℝ)⁻¹ := by
  rw [prepared,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
    Real.sq_sqrt (by positivity)]

end Qatlib.Papers.AmpEstBrass00.MainResults.Promise
