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
# Restricted return amplitudes and approximate energies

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
variable {h : A.IsHermitian}

/-- The restricted return amplitude contains precisely the selected
frequencies before taking its squared modulus. -/
theorem slice_return (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) (S : Finset V) (t : ℝ) :
    ⟪slice hh x S,walk H t x⟫_ℂ = FourierSum hh.eigenvalues (weights hh x) S t := by
  rw [slice,sum_inner,FourierSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,backwards hh,eigen (basis_level hh i),inner_smul_left,weights,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  have hu : (starRingEnd ℂ) (phase (hh.eigenvalues i) (-t)) = phase (hh.eigenvalues i) t := by
    rw [phase,phase,← Complex.exp_conj,map_mul,map_mul,map_neg,Complex.ofReal_neg,
      map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
    congr 1
    ring
  rw [hu]
  ring

/-- A spectral projection into a short interval is an approximate
eigenvector at its center. This estimate uses its actual norm. -/
theorem slice_residual (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) (hs : 0 ≤ σ)
    (he : ∀ j ∈ S, |a-hh.eigenvalues j| ≤ σ) :
    ‖op (shifted H a) (slice hh x S)‖ ≤ σ*‖slice hh x S‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← hh.eigenvectorBasis.sum_sq_norm_inner_right,
    ← hh.eigenvectorBasis.sum_sq_norm_inner_right (slice hh x S),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [coefficient hh,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  by_cases hj : j ∈ S
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (he j hj) 2)
      (sq_nonneg _)
  rw [slice_coordinate,ite_eq_right hj]
  simp

/-- Using a slice as the observation vector reduces the integrated
response to the scalar Fourier estimate. -/
theorem diffuse_response (hh : H.IsHermitian) (i : V) (ht : 0 ≤ T)
    (hs : 0 < σ) (hr : 0 ≤ r)
    (he : Diffuse hh.eigenvalues (weights hh (ket i)) S σ r) :
    response H i (slice hh (ket i) S) T ≤ T*r+2/σ := by
  rw [response]
  simp_rw [slice_return hh]
  exact he.integral (fun _ => sq_nonneg _) (weights_le hh (ket_norm i) S) hs ht hr

/-- If the selected indices do not contain a large local spectral
mass, their total amplitude change obeys a small bound. -/
theorem diffuse_change (hh : H.IsHermitian) (i : V) (ht : 0 ≤ T) (hp : 0 ≤ p)
    (hs : 0 < σ) (hr : 0 ≤ r)
    (he : Diffuse (hh.sub (mark_hermitian i)).eigenvalues
      (weights (hh.sub (mark_hermitian i)) (ket i)) S σ r) :
    2*p * ‖changeAt H i s (slice (hh.sub (mark_hermitian i)) (ket i) S) T‖ ≤
      p^2 * occupation H s i T + (T*r+2/σ) :=
  (change_bound hh i _ _ ht hp).trans
    (add_le_add le_rfl (diffuse_response _ i ht hs hr he))

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
