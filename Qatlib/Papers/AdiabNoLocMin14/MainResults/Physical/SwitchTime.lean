/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SwitchIsolation
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SwitchLeakage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restoring elapsed time after a positive energy rescaling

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

/-- Dividing energy by M and multiplying the duration by M leave the state unchanged.
Both evolutions use the fixed switching function in (84). -/
theorem restored (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (hm : 0 < M) (T s : ℝ) :
    evolution G W profile T s =
      Evolution.state (switch G W M) (M*T) (uniform V) s := by
  have hc := profile_properties.1.continuous
  have he (r : ℝ) : HasDerivAt (evolution G W profile T)
      ((-Complex.I*((M*T:ℝ):ℂ)) • switch G W M r (evolution G W profile T r)) r := by
    have hu : -Complex.I*((M*T:ℝ):ℂ)*((M⁻¹:ℝ):ℂ) = -Complex.I*(T:ℂ) := by
      have hM : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast
      field_simp
    rw [switch_eq,_root_.smul_apply,← Complex.coe_smul,smul_smul,hu]
    exact derivative G W hc _ _
  have hd : Continuous (switch G W M) := (smooth_path _ _).1.continuous
  have hh : ∀ r, IsSelfAdjoint (switch G W M r) :=
    hermitian_path _ _ (start_self G M) (finish_self W M)
  have h := Evolution.determined hd hh he s
  rw [initial G W hc] at h
  exact h

/-- The terminal spectral subspace survives the energy normalization. -/
theorem target (hm : 0 < M) (hd : 0 < d) (hx : AtLeast W x d)
    (hi : Isolated (finish (relative W x) M) (groundEnergy (finish (relative W x) M)) g)
    (v : EuclideanSpace ℂ V) (j : V) (hj : j ≠ x) :
    proj (finish (relative W x) M) (groundEnergy (finish (relative W x) M)) v j = 0 := by
  let A := finish (relative W x) M
  let z := proj A (groundEnergy A) v
  have hh : groundEnergy A = 0 := by
    let _ : Nonempty V := ⟨x⟩
    unfold A finish
    rw [bottom_scale (diagonal_real _) (inv_pos.mpr hm).le,problem_ground hd.le hx,mul_zero]
  have h : A z = groundEnergy A • z := DFunLike.congr_fun hi.mul_proj v
  rw [hh,zero_smul] at h
  change (M⁻¹ • lift (diagonal (relative W x))) z = 0 at h
  rw [_root_.smul_apply,smul_eq_zero] at h
  exact support hd hx (h.resolve_left (inv_ne_zero hm.ne')) hj

/-- The threshold in physical units retains one power of the energy scale. -/
def duration (M g : ℝ) := factor*M*(g⁻¹)^2*|Real.log (M/g)|^(12:ℕ)

/-- Exact cancellation between duration and the normalized inverse gap. -/
theorem rescaled_duration (M g : ℝ) : threshold (g/M) = M*duration M g := by
  rw [threshold,duration,inv_div,show g/M = (M/g)⁻¹ by rw [inv_div],Real.log_inv,
    abs_neg,div_eq_mul_inv]
  ring

end Smooth

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
