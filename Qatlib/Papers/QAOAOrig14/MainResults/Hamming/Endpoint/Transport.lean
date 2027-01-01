/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# A moving interface transported by both exact Schrödinger evolutions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

open Evolution
variable {T : ℝ}

/-- The unscaled auxiliary Hamiltonian is continuous for all real times. -/
theorem aux_continuous (n : ℕ) : Continuous (aux n) := by
  rw [show aux n = fun t => lift (spinH0 n)+t • velocity n by funext;rw [aux_eq]]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- The auxiliary Hamiltonian is self-adjoint at every real interpolation coordinate. -/
theorem aux_self (n : ℕ) (s : ℝ) : IsSelfAdjoint (aux n s) := lift_self (well_self _ _)

/-- The spatial cut costs an exponentially small error on the moving band. -/
theorem band_leak (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖defect n s*band n s‖ ≤ leak n := by
  have hδ : 1-s ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hs.2,by linarith [hs.1]⟩
  have hh := longRun_leak hr hδ (right_mem_Icc.mpr zero_le_one)
  rw [projection_eq,mul_one,sub_sub_cancel] at hh
  exact hh

/-- Moving cut in the interaction picture. -/
def transport (n : ℕ) (T s : ℝ) :=
  star (U (actual n) T s)*side n*band n s*U (aux n) T s

/-- Projector commutation cancels the internal Hamiltonian, even though
the physical state need not lie on a physical eigenbranch. -/
theorem transport_derivative (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) (T : ℝ) :
    HasDerivAt (transport n T)
      (star (U (actual n) T s)*((Complex.I*(T:ℂ)) • (defect n s*band n s)+
        side n*deriv (band n) s)*U (aux n) T s) s := by
  have h := (((derivative_adjoint (actual_continuous n) (actual_self n) T s).mul_const
    (side n)).fun_mul (band_speed hr hs).1.hasDerivAt).fun_mul
      (Evolution.derivative (aux_continuous n) T s)
  have hi := at_time hr hs
  have he : aux n s*band n s = band n s*aux n s := hi.mul_proj.trans hi.proj_mul.symm
  convert h using 1
  · rfl
  rw [defect,sub_mul,mul_assoc (side n) (aux n s),he]
  unfold generator
  simp only [neg_mul,neg_smul,smul_mul_assoc,mul_smul_comm,smul_sub,mul_neg,neg_neg]
  noncomm_ring

/-- Speed bound in open time. Only the leakage multiplies T. -/
theorem transport_bound (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) (ht : 0 < T) :
    ‖deriv (transport n T) s‖ ≤ T*leak n+2640*(n:ℝ)^10 := by
  rw [(transport_derivative hr hs T).deriv,CStarRing.norm_mul_mem_unitary _
    (unitary_U (aux_continuous n) (aux_self n) T s),
    CStarRing.norm_mem_unitary_mul _
      (Unitary.star_mem (unitary_U (actual_continuous n) (actual_self n) T s))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (band_leak hr hs) ht.le
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (side_bound n)).trans
      (band_speed hr hs).2)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
