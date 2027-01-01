/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SpectralSlice
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.FrequencyMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Extracting a short energy interval with substantial amplitude change

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral
variable {E f : V → ℝ} {S D : Finset V}


/-- Extremizing amplitude minus a multiple of the mass avoids a
partition into predetermined bins. The output interval can follow the
spectrum of the particular marked matrix. -/
theorem extract_interval (E f : V → ℝ) (J : Finset V → ℂ)
    (hadd : ∀ S D : Finset V, D ⊆ S → J (S \ D)+J D = J S)
    (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ 1) (he : 0 < ε)
    (hj : ε/2 ≤ ‖J Finset.univ‖)
    (hd : ∀ S, Diffuse E f S σ r → ‖J S‖ ≤ ε/4) :
    ∃ a : ℝ, ∃ D : Finset V, (∀ i ∈ D, |a-E i| ≤ σ) ∧ ε/8*r < ‖J D‖ := by
  let score := fun S : Finset V => ‖J S‖ - ε/8 * (∑ i ∈ S, f i)
  obtain ⟨S,_,hm⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  have hh : ¬ Diffuse E f S σ r := by
    intro h
    have hu := hm Finset.univ (Finset.mem_univ _)
    unfold score at hu
    have hp := Finset.sum_nonneg (s := S) (fun i _ => hf i)
    linarith [hd S h,mul_nonneg he.le hp,mul_le_mul_of_nonneg_left hs he.le]
  unfold Diffuse at hh
  push Not at hh
  obtain ⟨a,ha⟩ := hh
  let D := around E S a σ
  have hD : D ⊆ S := Finset.filter_subset _ _
  refine ⟨a,D,fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  have hv := hm (S \ D) (Finset.mem_univ _)
  unfold score at hv
  have hq := norm_add_le (J (S \ D)) (J D)
  rw [hadd _ _ hD] at hq
  have ht := mul_lt_mul_of_pos_left ha he
  have hu := congrArg (fun t => ε*t) (Finset.sum_sdiff hD (f := f))
  change ε*r < ε * ∑ i ∈ D, f i at ht
  linarith

/-- Decomposing a spectral slice decomposes its contribution to the
amplitude change additively, even across repeated levels. -/
theorem slice_add (hh : A.IsHermitian) (h : D ⊆ S) (x : EuclideanSpace ℂ V) :
    slice hh x (S \ D) + slice hh x D = slice hh x S :=
  Finset.sum_sdiff h

/-- Additivity for a single marked measurement. -/
theorem change_add (hh : A.IsHermitian) (h : D ⊆ S) (H : Matrix V V ℂ) (i : V)
    (x s : EuclideanSpace ℂ V) (T : ℝ) :
    changeAt H i s (slice hh x (S \ D)) T + changeAt H i s (slice hh x D) T =
      changeAt H i s (slice hh x S) T := by
  rw [changeAt,changeAt,changeAt,← inner_add_left,slice_add hh h]

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
