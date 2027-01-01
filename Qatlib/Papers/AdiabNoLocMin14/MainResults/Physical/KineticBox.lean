/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GapSchedule
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearIsolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform norm bounds for the two endpoint Hamiltonians of the algorithm

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

/-- Subtracting the energy at the designated site controls the diagonal norm by the range. -/
def relative (W : V → ℝ) (x : V) (i : V) := W i-W x

/-- The real symmetric driver is positive and has the constants in its kernel. -/
theorem kinetic_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsHermitian := by
  simpa [pathOp] using path_real G 0 0

omit [Fintype V] in
/-- The real diagonal operator is Hermitian. -/
theorem diagonal_real (W : V → ℝ) : (diagonal W).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    by_cases h : i = j
    · subst j
      simp
    · simp [h,Ne.symm h]

/-- Constant modes are annihilated by the kinetic operator. -/
theorem constant (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    G.lapMatrix ℝ *ᵥ (fun _ => a) = 0 := by
  funext i
  simp [SimpleGraph.lapMatrix_mulVec_apply]

/-- The kinetic form is the unweighted version of the edge form. -/
theorem kinetic_form (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    qform (G.lapMatrix ℝ) u = edgeForm G 1 u := by
  have he : IsEigenstate G 0 1 0 := by
    have hz : hamiltonian G 0 = G.lapMatrix ℝ := by simp [hamiltonian]
    rw [IsEigenstate,hz,zero_smul]
    exact constant G 1
  simpa [hamiltonian] using (transform he u).symm

omit [DecidableEq V] in
/-- Summing the square of the first endpoint over the directed edges counts its degree. -/
theorem first_end (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    (∑ i, ∑ j, edge G 1 i j*u i^2) = ∑ i, (G.degree i:ℝ)*u i^2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [edge,Pi.one_apply,one_mul,ite_mul,zero_mul,← Finset.sum_filter]
  have he : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by
    ext j
    simp
  rw [he,Finset.sum_const,SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul]

/-- The inequality (uᵢ−uⱼ)² ≤ 2(uᵢ²+uⱼ²) controls the whole kinetic spectrum. -/
theorem kinetic_bound (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    qform (G.lapMatrix ℝ) u ≤ 2*G.maxDegree*∑ i, u i^2 := by
  have hh : (∑ i, ∑ j, edge G 1 i j*u j^2) = ∑ i, (G.degree i:ℝ)*u i^2 := by
    rw [Finset.sum_comm,← first_end]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [edge_flip G 1 j i]
  have hd : (∑ i, (G.degree i:ℝ)*u i^2) ≤ G.maxDegree*∑ i, u i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast G.degree_le_maxDegree i) (sq_nonneg _)
  have h (i j : V) : costEdge G 1 u i j ≤
      2*(edge G 1 i j*u i^2 + edge G 1 i j*u j^2) := by
    simp only [costEdge,edge,Pi.one_apply,one_mul]
    split
    · nlinarith [sq_nonneg (u i+u j)]
    · simp
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,first_end,hh] at hb
  rw [kinetic_form,edgeForm]
  linarith

/-- Complex operator-norm bound for the unscaled graph Laplacian. -/
theorem kinetic_norm (G : SimpleGraph V) [DecidableRel G.Adj] :
    ‖lift (G.lapMatrix ℝ)‖ ≤ 2*G.maxDegree := by
  apply norm_bound (kinetic_real G) (by positivity)
  intro u hu
  exact ⟨kinetic_nonneg G u,(kinetic_bound G u).trans_eq (by rw [hu,mul_one])⟩

omit [DecidableEq V] in
/-- Once the minimum is subtracted all diagonal entries are between zero and the range. -/
theorem relative_range [Nonempty V] (hd : 0 ≤ d) (hx : AtLeast W x d) (i : V) :
    relative W x i ∈ Icc (0:ℝ) (width W) :=
  ⟨sub_nonneg.mpr (minimal hd hx i),inside_width W i x⟩

/-- Rayleigh interval of the translated diagonal matrix. -/
theorem potential_box [Nonempty V] (hd : 0 ≤ d) (hx : AtLeast W x d)
    (u : V → ℝ) (hu : ∑ i, u i^2 = 1) :
    qform (diagonal (relative W x)) u ∈ Icc (0:ℝ) (width W) := by
  have he : qform (diagonal (relative W x)) u = ∑ i, relative W x i*u i^2 := by
    simp only [qform,dotProduct,mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (relative_range hd hx i).1 (sq_nonneg _),?_⟩
  calc
    _ ≤ ∑ i, width W*u i^2 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (relative_range hd hx i).2 (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,hu,mul_one]

/-- The energy scale on the diagonal uses the full potential range. -/
theorem potential_norm [Nonempty V] (hd : 0 ≤ d) (hx : AtLeast W x d) :
    ‖lift (diagonal (relative W x))‖ ≤ width W :=
  norm_bound (diagonal_real _) (width_nonneg W) (potential_box hd hx)

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
