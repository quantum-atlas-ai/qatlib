/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeLinearPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Initial state in the actual symmetric subspace

The weight basis is orthonormal. Its positive amplitudes give the
uniform probability on each individual bit string when expanded
in the symmetric basis.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open LinearEvolution Matrix Real Set
open scoped Matrix.Norms.L2Operator
variable {n m : ℕ} {d : ℝ}

/-- Uniform initial state compressed by Hamming weight. -/
def initial (n : ℕ) : EuclideanSpace ℂ (Fin (n+1)) :=
  WithLp.toLp 2 (Complex.ofRealHom ∘ base n (1/2))

/-- The squared amplitude of a layer is its multiplicity times the
common initial string mass. -/
theorem initial_layer (n : ℕ) (i : Fin (n+1)) :
    ‖initial n i‖^2 = (Nat.choose n i.val:ℝ)*(1/2:ℝ)^n := by
  change ‖(base n (1/2) i:ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,base,dress,mul_one,
    root_sq (by constructor <;> norm_num) (by omega),Coherent.mass]
  rw [show (1:ℝ)-1/2=1/2 by norm_num,mul_assoc,← pow_add,
    Nat.add_sub_of_le (by omega : i.val ≤ n)]

/-- Normalization in the complex Hilbert norm. -/
theorem initial_norm (n : ℕ) : ‖initial n‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,one_pow]
  change ∑ i, ‖(base n (1/2) i:ℂ)‖^2 = 1
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using (initial_mode n).1

/-- The real zero mode is also killed by the complex driver. -/
theorem initial_zero (n : ℕ) : lift (unitDriver n) (initial n) = 0 := by
  apply WithLp.ofLp_injective
  funext i
  change (Complex.ofRealHom.mapMatrix (unitDriver n) *ᵥ (Complex.ofRealHom ∘ base n (1/2))) i = 0
  rw [RingHom.mapMatrix_apply,← RingHom.map_mulVec,(initial_mode n).2]
  simp

private theorem nonzero (n : ℕ) : base n (1/2) ≠ 0 := by
  intro h
  have hn := (initial_mode n).1
  rw [h] at hn
  simp at hn

/-- The scaled initial operator has ground energy zero. -/
theorem driver_zero (n : ℕ) (hd : 0 < d) :
    groundEnergy (lift (d • unitDriver n)) = 0 := by
  have hh := (unitDriver_isHermitian n).smul
    (show IsSelfAdjoint d by simp [IsSelfAdjoint])
  apply energy_zero hh (b := d*n) _ (nonzero n)
  · rw [Matrix.smul_mulVec,(initial_mode n).2,smul_zero]
  · intro v hv
    rw [Coherent.mean_smul]
    exact ⟨mul_nonneg hd.le (driver_range v hv).1,
      mul_le_mul_of_nonneg_left (driver_range v hv).2 hd.le⟩

/-- The actual initial projection fixes the compressed uniform state. -/
theorem starts (hm : 0 < m) (hd : 0 < d) :
    (path hm hd).P 0 (initial (4*m)) = initial (4*m) := by
  have hh : (path hm hd).H 0 = lift (d • unitDriver (4*m)) := by
    rw [path_eq]
    simp [spikeField]
  have h : Isolated ((path hm hd).H 0) (groundEnergy ((path hm hd).H 0)) (path hm hd).g :=
    (path hm hd).isolated _ (left_mem_Icc.mpr zero_le_one)
  apply (h.fixes_iff _).mpr
  rw [hh,driver_zero _ hd,lift_scale,_root_.smul_apply,initial_zero,
    smul_zero,zero_smul]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
