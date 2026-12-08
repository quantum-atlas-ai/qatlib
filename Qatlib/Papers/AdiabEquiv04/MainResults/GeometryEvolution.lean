/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPhysicalNorm
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockProjection
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLegalEndpoints
public import Qatlib.Papers.AdiabEquiv04.MainResults.PhysicalClockTime

@[expose] public section

/-!
# The physical-time evolution of the geometrical Hamiltonian

[AharonovEtAl2007Adiabatic], Theorem 4.1, uses the repaired
two-dimensional path in its full physical space. The common
input and clock penalties contribute to the physical Hamiltonian
and cancel from the drive.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The full geometrical path is the affine interpolation of its actual endpoint operators. -/
theorem geometry_path_affine {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (J s : ℝ) :
    geometryPath h C J s = (geometryPath h C J 0).path (geometryPath h C J 1) s := by
  have he (A B : Hamiltonian (Basis n R)) (hm : A.mat = B.mat) : A = B := by
    cases A
    cases B
    simp_all
  apply he
  simp only [geometryPath, geometryBasePath, Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul,
    Complex.ofReal_zero, Complex.ofReal_one, sub_zero, sub_self, zero_smul, one_smul, add_zero, zero_add,
    Complex.ofReal_sub]
  module

/-- The endpoint difference contains only propagation and clock initialization. -/
theorem geometry_drive_eq {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (J : ℝ) :
    (geometryPath h C J 1).mat - (geometryPath h C J 0).mat =
      (geometryPropagation h C).mat -
        (geometryClockInit (R := R) (Nat.lt_of_lt_of_le (by decide : 0 < 2) h)).mat := by
  simp only [geometryPath, geometryBasePath, Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul,
    Complex.ofReal_zero, Complex.ofReal_one, sub_zero, sub_self, zero_smul, one_smul, add_zero, zero_add]
  abel

/-- The actual half-sum of the geometrical propagation terms has norm at most twice the length. -/
theorem geometry_propagation_norm {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) :
    ‖(geometryPropagation h C).mat‖ ≤ 2 * (clockLength n R : ℝ) := by
  let L := clockLength n R
  let S := ∑ l : Fin L, (propagationAt h C l).mat
  have hterm (l : Fin L) : ‖(propagationAt h C l).mat‖ ≤ 4 := by
    unfold propagationAt
    split
    · exact physical_downward_norm _ C
    · exact physical_return_norm _
  have hsum : ‖S‖ ≤ 4 * (L : ℝ) := by
    calc
      _ ≤ ∑ l : Fin L, ‖(propagationAt h C l).mat‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin L, (4 : ℝ) := Finset.sum_le_sum (fun l _ => hterm l)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  change ‖(((1 / 2 : ℝ) : ℂ) • S)‖ ≤ 2 * (L : ℝ)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith

/-- The actual drive has norm at most twice the arranged length plus one. -/
theorem geometry_drive_norm {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (J : ℝ) :
    ‖(geometryPath h C J 1).mat - (geometryPath h C J 0).mat‖ ≤
      2 * (clockLength n R : ℝ) + 1 := by
  rw [geometry_drive_eq]
  exact (norm_sub_le _ _).trans (add_le_add (geometry_propagation_norm h C) (physical_clock_init_norm _))

/-- The actual uniform zero-input time-zero history vector is normalized. -/
theorem geometry_initial_normalized {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    IsNormalized (geometryGamma hn C 0 (fun _ => 0)) := by
  intro hn
  obtain ⟨hg, he⟩ := geometry_legal_initial_ground h hL C
  rw [← he]
  exact (normSq_isometry _ (gamma_embed_isometry hn C) _).trans hg.1

/-- The actual time-zero history is a ground vector on the entire physical lattice. -/
theorem geometry_initial_ground {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (J : ℝ) (hJ : 0 ≤ J) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    IsGroundVector (geometryPath h C J 0) (geometryGamma hn C 0 (fun _ => 0)) := by
  intro hn
  let γ := geometryGamma hn C 0 (fun _ => 0)
  let A := (geometryClockInit (R := R) hn).mat
  let B := (geometryInput n R).mat
  let D := (repairedClockHamiltonian (R := R) hn).mat
  have hM : (geometryPath h C J 0).mat = A + B + (J : ℂ) • D := by
    simp only [geometryPath, geometryBasePath, Hamiltonian.add, Hamiltonian.path, Hamiltonian.realSmul,
      Complex.ofReal_zero, Complex.ofReal_one, sub_zero, zero_smul, one_smul, add_zero]
    rfl
  have hA : A *ᵥ γ = 0 := by
    have he := geometry_clock_init_sector hn 0 γ (geometry_gamma_sector hn C 0 (fun _ => 0))
    simpa using he
  have hB : B *ᵥ γ = 0 := by
    have he := geometry_gamma_input_eigen hn C (0 : Fin (clockLength n R + 1)) (fun _ => 0)
    simpa using he
  have hD : D *ᵥ γ = 0 := by
    obtain ⟨_, he⟩ := geometry_legal_initial_ground h hL C
    change (repairedClockHamiltonian hn).mat *ᵥ geometryGamma hn C 0 (fun _ => 0) = 0
    rw [← he]
    exact geometry_gamma_clock_zero hn C _
  have hZero : (geometryPath h C J 0).mat *ᵥ γ = 0 := by
    rw [hM, add_mulVec, add_mulVec, smul_mulVec, hA, hB, hD]
    simp
  have hBp (v : Vector (Basis n R)) : 0 ≤ rayleigh B v := by
    change 0 ≤ rayleigh (∑ i : Fin n, basisProj (fun w : Basis n R => w (i, 0) = .down)) v
    rw [rayleigh_finset_sum]
    exact Finset.sum_nonneg (fun _ _ => basisProj_isPositive _ v)
  have hDp (v : Vector (Basis n R)) : 0 ≤ rayleigh D v := by
    rw [repaired_clock_rayleigh]
    exact Finset.sum_nonneg (fun w _ =>
      mul_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num)) (Complex.normSq_nonneg _))
  refine ⟨geometry_initial_normalized h hL C, fun v _ => ?_⟩
  rw [show rayleigh (geometryPath h C J 0).mat γ = 0 by
      rw [rayleigh, hZero, dotProduct_zero, Complex.zero_re],
    hM, rayleigh_add, rayleigh_add, rayleigh_real_smul]
  exact add_nonneg (add_nonneg (basisProj_isPositive _ v) (hBp v)) (mul_nonneg hJ (hDp v))

/-- The scheduled dynamics start in the actual physical time-zero history. -/
def geometryEvolution {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (J T : ℝ) :
    Vector (Basis n R) :=
  orderedEvolution (fun t => (-Complex.I) • (geometryPath h C J (t / T)).mat) 0 T *ᵥ
    geometryGamma (Nat.lt_of_lt_of_le (by decide : 0 < 2) h) C 0 (fun _ => 0)

/-- The physical Hamiltonian is continuous in the interpolation parameter. -/
theorem geometry_path_continuous {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (J : ℝ) :
    Continuous (fun s => (geometryPath h C J s).mat) := by
  have he : (fun s => (geometryPath h C J s).mat) = fun s =>
      ((geometryPath h C J 0).path (geometryPath h C J 1) s).mat := by
    funext s
    exact congrArg Hamiltonian.mat (geometry_path_affine h C J s)
  rw [he]
  simp only [Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul]
  fun_prop

/-- The actual physical evolution is normalized. -/
theorem geometry_evolution_normalized {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (J T : ℝ) : IsNormalized (geometryEvolution h C J T) := by
  let K := fun t => -((geometryPath h C J (t / T)).mat)
  have hK : Continuous K := ((geometry_path_continuous h C J).comp (by fun_prop)).neg
  have hH (t : ℝ) : (K t).IsHermitian := (geometryPath h C J (t / T)).herm.neg
  have hU : orderedEvolution (fun t => (-Complex.I) • (geometryPath h C J (t / T)).mat)
      0 T ∈ unitaryGroup (Basis n R) ℂ := by
    simpa only [K, smul_neg, neg_smul] using
      ordered_evolution_hermitian_unitary (Basis n R) K hK hH 0 T
  exact (normSq_isometry _ (Matrix.mem_unitaryGroup_iff'.mp hU) _).trans
    (geometry_initial_normalized h hL C)

/-- The unit-interval sweep equals the actual ordered physical-time evolution. -/
theorem geometry_sweep_eq {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R)
    (J T : ℝ) (hT : T ≠ 0) :
    orderedEvolution (fun s => (-(Complex.I * (T : ℂ))) • (geometryPath h C J s).mat)
      0 1 *ᵥ geometryGamma (Nat.lt_of_lt_of_le (by decide : 0 < 2) h) C 0 (fun _ => 0) =
      geometryEvolution h C J T := by
  rw [geometryEvolution, schrodinger_physical_time _ (geometry_path_continuous h C J) T hT]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
