/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.LinearRate
public import Qatlib.Papers.SwitchAdiab12.MainResults.InterpolatingHamiltonian
public import Qatlib.Papers.SwitchAdiab12.MainResults.RuntimeEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact bump interpolation and its energy scale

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

namespace Smooth

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation

/-- The normalized bump takes values on the original closed path. -/
theorem interval {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : profile s ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,_,h0,h1,_⟩ := profile_properties
  exact ⟨h0.symm.le.trans (monotone_profile hs.1),(monotone_profile hs.2).trans h1.le⟩

/-- The bottom of the complex operator and the first real matrix eigenvalue agree. -/
theorem bottom [Nonempty V] {A : Matrix V V ℝ} (ha : A.IsHermitian) :
    groundEnergy (lift A) = low ha := by
  have h : IsLeast (spectrum ℝ (lift A)) (low ha) := by
    rw [lift_spectrum,ha.spectrum_real_eq_range_eigenvalues]
    refine ⟨⟨bottomIndex V,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact low_le ha i
  exact h.csInf_eq

omit [Fintype V] [DecidableEq V] in
/-- The Hermitian input matrix after a real change of units. -/
theorem hermitian_scale {A : Matrix V V ℝ} (ha : A.IsHermitian) (a : ℝ) :
    (a • A).IsHermitian := ha.smul (show IsSelfAdjoint a from star_trivial _)

/-- A positive scalar changes the ground energy by the same factor. -/
theorem bottom_scale [Nonempty V] {A : Matrix V V ℝ} (h : A.IsHermitian)
    (ha : 0 ≤ a) :
    groundEnergy (a • lift A) = a * groundEnergy (lift A) := by
  rw [← lift_scale,bottom (hermitian_scale h a),bottom h]
  have he := low_affine (hermitian_scale h a) h (a := 0) ha (fun u => by
    simp only [qform,smul_mulVec,dotProduct_smul,smul_eq_mul,zero_mul,add_zero])
  rwa [add_zero] at he

/-- Normalized kinetic endpoint. -/
def start (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℝ) :=
  M⁻¹ • lift (G.lapMatrix ℝ)

/-- Normalized problem endpoint, for a zero minimum. -/
def finish (W : V → ℝ) (M : ℝ) := M⁻¹ • lift (diagonal W)

/-- Actual order-two Gevrey interpolation at the normalized energy scale. -/
def switch (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (M : ℝ) :=
  path (start G M) (finish W M)

/-- The switches have exactly the same profile before and after normalizing energies. -/
theorem switch_eq (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (M s : ℝ) :
    switch G W M s = M⁻¹ • operator G W (profile s) := by
  rw [switch,path,start,finish,← affine,velocity,smul_add,smul_comm M⁻¹ (profile s),smul_sub M⁻¹]

/-- The lifted matrix after the energy change. -/
theorem switch_matrix (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (M s : ℝ) :
    switch G W M s = lift (M⁻¹ • pathOp G W (profile s)) := by
  rw [switch_eq,lift_scale,operator]

/-- Normalize the driver without replacing the graph. -/
theorem start_norm (hm : 0 < M) (hd : 2*(G.maxDegree:ℝ) ≤ M) :
    ‖start G M‖ ≤ 1 := by
  rw [start,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),inv_mul_le_iff₀ hm,
    mul_one]
  exact (kinetic_norm G).trans hd

/-- Normalize the terminal potential after subtracting its minimum. -/
theorem finish_norm [Nonempty V] (hm : 0 < M) (hd : 0 ≤ d) (hx : AtLeast W x d)
    (hw : width W ≤ M) : ‖finish (relative W x) M‖ ≤ 1 := by
  rw [finish,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),inv_mul_le_iff₀ hm,
    mul_one]
  exact (potential_norm hd hx).trans hw

end Smooth

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
