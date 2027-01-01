/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SiteWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coherent spectral witnesses have a large Gram matrix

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
variable {Y : V → EuclideanSpace ℂ V}

/-- Total absolute mass of the Gram matrix on a finite index set. -/
def gramMass (Y : V → EuclideanSpace ℂ V) (S : Finset V) :=
  ∑ i ∈ S, ∑ j ∈ S, ‖⟪Y i,Y j⟫_ℂ‖

/-- Total weight on a common reference state. -/
def frameWeight (Y : V → EuclideanSpace ℂ V) (S : Finset V) (s : EuclideanSpace ℂ V) :=
  ∑ i ∈ S, ‖⟪Y i,s⟫_ℂ‖^2

omit [DecidableEq V] in
/-- Comparison with the frame operator applied to the common state. -/
theorem frame_lower (Y : V → EuclideanSpace ℂ V) (S : Finset V) (hs : ‖s‖ = 1) :
    frameWeight Y S s ≤ ‖∑ i ∈ S, ⟪Y i,s⟫_ℂ • Y i‖ := by
  let z := ∑ i ∈ S, ⟪Y i,s⟫_ℂ • Y i
  have he : (frameWeight Y S s:ℂ) = ⟪s,z⟫_ℂ := by
    unfold z frameWeight
    rw [Complex.ofReal_sum,inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right,← inner_conj_symm s (Y i),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hf := norm_inner_le_norm (𝕜 := ℂ) s z
  rw [← he,Complex.norm_real,Real.norm_eq_abs,hs,one_mul] at hf
  exact (le_abs_self _).trans hf

omit [DecidableEq V] in
/-- Linear combinations with subunit scalar coefficients are controlled
by the absolute Gram mass. -/
theorem gram_majorant {f : V → ℂ} (hf : ∀ i ∈ S, ‖f i‖ ≤ 1)
    (Y : V → EuclideanSpace ℂ V) :
    ‖∑ i ∈ S, f i • Y i‖^2 ≤ gramMass Y S := by
  let z := ∑ i ∈ S, f i • Y i
  have he : ‖z‖^2 = ‖⟪z,z⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  change ‖z‖^2 ≤ _
  rw [he]
  unfold z
  rw [sum_inner]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [inner_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (by positivity) (hf i hi)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hf j hj))

omit [DecidableEq V] in
/-- A common reference forces pairwise overlap. -/
theorem gram_frame (hs : ‖s‖ = 1) (hy : ∀ i ∈ S, ‖Y i‖ ≤ 1) :
    frameWeight Y S s ^ 2 ≤ gramMass Y S := by
  have ht (i : V) (hi : i ∈ S) : ‖⟪Y i,s⟫_ℂ‖ ≤ 1 :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by rw [hs,mul_one]; exact hy i hi)
  exact (pow_le_pow_left₀ (by unfold frameWeight; positivity) (frame_lower Y S hs) 2).trans
    (gram_majorant ht _)

omit [DecidableEq V] in
/-- Two possible common references suffice. This covers the original
input and its free evolution to the same terminal time. -/
theorem gram_two (hs : ‖s‖ = 1) (hx : ‖x‖ = 1) (hq : 0 ≤ q)
    (hy : ∀ i ∈ S, ‖Y i‖ ≤ 1)
    (he : ∀ i ∈ S, q ≤ ‖⟪Y i,s⟫_ℂ‖ ∨ q ≤ ‖⟪Y i,x⟫_ℂ‖) :
    ((S.card:ℝ)*q^2)^2 ≤ 4*gramMass Y S := by
  have hu (i : V) (hi : i ∈ S) :
      q^2 ≤ ‖⟪Y i,s⟫_ℂ‖^2 + ‖⟪Y i,x⟫_ℂ‖^2 := by
    rcases he i hi with h|h
    · exact (pow_le_pow_left₀ hq h 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    exact (pow_le_pow_left₀ hq h 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hf : (S.card:ℝ)*q^2 ≤ frameWeight Y S s + frameWeight Y S x := by
    simpa only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,frameWeight]
      using Finset.sum_le_sum hu
  refine (pow_le_pow_left₀ (by positivity) hf 2).trans ?_
  nlinarith [gram_frame hs hy,gram_frame hx hy,sq_nonneg (frameWeight Y S s - frameWeight Y S x)]

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
