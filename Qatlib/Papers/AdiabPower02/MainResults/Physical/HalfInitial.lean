/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.HalfRate
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Driven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Initial ground projection and the two register representations

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Tracking

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
variable {T : ℝ}

open Qatlib.Papers.AdiabLimit07.MainResults

/-- The coordinate register viewed with its physical Hilbert norm. -/
def ket (v : QState (Reg n)) : EuclideanSpace ℂ (Reg n) := WithLp.toLp 2 v

/-- The Hilbert norm agrees with the probability convention. -/
theorem norm_ket (v : QState (Reg n)) : ‖ket v‖ = Real.sqrt (nrmSq v) :=
  PiLp.norm_eq_of_L2 _

/-- Unit vector in either representation. -/
theorem unit_ket {v : QState (Reg n)} (h : Normalized v) : ‖ket v‖ = 1 := by
  rw [norm_ket,show nrmSq v = 1 from h,Real.sqrt_one]

/-- Ground energy is preserved under complexification. -/
theorem energy (f : Reg n → ℝ) (s : ℝ) :
    groundEnergy (lift (field f s)) = bottom f s := by
  apply IsLeast.csInf_eq
  rw [lift_spectrum,(field_hermitian f s).spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨bottomIndex _,rfl⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact low_le _ i

/-- At time zero the kinetic energy of the uniform state is zero. -/
theorem initial_ground (f : Reg n → ℝ) :
    lift (field f 0) (ket (Uniform (Reg n))) = 0 := by
  apply WithLp.ofLp_injective
  let v : Reg n → ℝ := fun _ => (Real.sqrt (Fintype.card (Reg n)))⁻¹
  have he : field f 0 *ᵥ v = 0 := by
    funext i
    rw [field_action]
    simp [v]
    ring
  have hv : Uniform (Reg n) = Complex.ofRealHom ∘ v := by
    funext i
    simp [Uniform,v]
  rw [hv]
  change Complex.ofRealHom.mapMatrix (field f 0) *ᵥ (Complex.ofRealHom ∘ v) = 0
  funext i
  rw [RingHom.mapMatrix_apply,← RingHom.map_mulVec,he]
  simp

/-- The bottom ordered level at the starting point is zero. -/
theorem initial_energy (f : Reg n → ℝ) : bottom f 0 = 0 := by
  have h : field f 0 = field (cost (Equiv.refl (Bits n))) 0 := by simp [field]
  have hb : bottom f 0 = n*ProductState.base 0 := by
    rw [← energy f,h,energy]
    exact ProductState.first n le_rfl
  simpa [ProductState.base,ProductState.splitSize] using hb

/-- The actual initial vector belongs to the ground space selected by the
spectral theorem for the half-path. -/
theorem initial [NeZero n] (h : Separated f) :
    (data h).P 0 (ket (Uniform (Reg n))) = ket (Uniform (Reg n)) := by
  let v := ket (Uniform (Reg n))
  have hc := (data h).isolated 0 (left_mem_Icc.mpr zero_le_one)
  have hh : shifted ((data h).H 0) (groundEnergy ((data h).H 0)) v = 0 := by
    rw [actual,zero_div,energy,initial_energy,shifted,zero_smul,sub_zero]
    exact initial_ground f
  have he := DFunLike.congr_fun hc.reduced_shift v
  change reduced _ _ (shifted ((data h).H 0) (groundEnergy ((data h).H 0)) v) =
    v - (data h).P 0 v at he
  rw [hh,map_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

end Tracking

end Qatlib.Papers.AdiabPower02.MainResults.Physical
