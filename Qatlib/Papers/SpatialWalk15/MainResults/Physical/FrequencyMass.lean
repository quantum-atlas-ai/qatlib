/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.FreePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite spectral sum and its integrated squared modulus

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


/-- Positive-frequency mass inside one real energy window, restricted
to the selected eigenbasis indices. -/
def around (E : V → ℝ) (S : Finset V) (a σ : ℝ) :=
  S.filter (fun i => |a-E i| ≤ σ)

/-- Local spectrum without a heavy energy interval. -/
def Diffuse (E f : V → ℝ) (S : Finset V) (σ r : ℝ) :=
  ∀ a : ℝ, ∑ i ∈ around E S a σ, f i ≤ r

/-- One restricted return amplitude, a finite weighted sum of phases. -/
def FourierSum (E f : V → ℝ) (S : Finset V) (t : ℝ) :=
  ∑ i ∈ S, (f i:ℂ)*phase (E i) t

omit [Fintype V] [DecidableEq V] in
/-- Square of the modulus as a sum over energy differences. -/
theorem fourier_square (E f : V → ℝ) (S : Finset V) (t : ℝ) :
    ((‖FourierSum E f S t‖^2:ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, ((f i*f j:ℝ):ℂ)*phase (E i-E j) t := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,FourierSum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,← phase_difference]
  ring

omit [Fintype V] [DecidableEq V] in
/-- The expansion can be integrated term by term. -/
theorem fourier_integral (E f : V → ℝ) (S : Finset V) (T : ℝ) :
    ((∫ t in (0:ℝ)..T, ‖FourierSum E f S t‖^2:ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, ((f i*f j:ℝ):ℂ)*(∫ t in (0:ℝ)..T, phase (E i-E j) t) := by
  let F := fun (i j : V) (t : ℝ) => ((f i*f j:ℝ):ℂ)*phase (E i-E j) t
  have hc (i j : V) : Continuous (F i j) :=
    continuous_const.mul (phase_continuous _)
  have hi (i : V) (_ : i ∈ S) :
      IntervalIntegrable (fun t => ∑ j ∈ S, F i j t) volume 0 T :=
    (continuous_finsetSum S (fun j _ => hc i j)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [fourier_square]
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := F i)
    (fun j _ => (hc i j).intervalIntegrable 0 T)]
  simp only [F,intervalIntegral.integral_const_mul]

omit [Fintype V] [DecidableEq V] in
/-- The sum of all close-pair and separated-pair majorants is bounded
by the local mass threshold times T plus a frequency-tail term. -/
theorem Diffuse.total (h : Diffuse E f S σ r) (hf : ∀ i, 0 ≤ f i)
    (hm : ∑ i ∈ S, f i ≤ 1) (hs : 0 < σ) (ht : 0 ≤ T) (hr : 0 ≤ r) :
    ∑ i ∈ S, ∑ j ∈ S, f i*f j*((if |E i-E j| ≤ σ then T else 0)+2/σ) ≤ T*r+2/σ := by
  have hu (i : V) (_ : i ∈ S) :
      ∑ j ∈ S, f i*f j*((if |E i-E j| ≤ σ then T else 0)+2/σ) ≤ f i*(T*r+2/σ) := by
    have he (j : V) : f i*f j*((if |E i-E j| ≤ σ then T else 0)+2/σ) =
        f i*(T*(if |E i-E j| ≤ σ then f j else 0)+(2/σ)*f j) := by
      split <;> ring
    simp_rw [he]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,← Finset.sum_filter]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (h _) ht)
        (mul_le_of_le_one_right (by positivity) hm)) (hf i)
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) hm

omit [Fintype V] [DecidableEq V] in
/-- Diffuseness bounds the integrated return probability. -/
theorem Diffuse.integral (h : Diffuse E f S σ r) (hf : ∀ i, 0 ≤ f i)
    (hm : ∑ i ∈ S, f i ≤ 1) (hs : 0 < σ) (ht : 0 ≤ T) (hr : 0 ≤ r) :
    ∫ t in (0:ℝ)..T, ‖FourierSum E f S t‖^2 ≤ T*r+2/σ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,fourier_integral]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h.total hf hm hs ht hr))
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf i) (hf j))]
  exact mul_le_mul_of_nonneg_left (return_kernel _ _ ht hs) (mul_nonneg (hf i) (hf j))

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
