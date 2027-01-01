/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SwitchScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The order-two Gevrey projection estimate specialized to a normalized interpolation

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

open scoped Topology

/-- The dimension-independent constant for the fixed switching profile. -/
def factor := Branch.timeConstant 2 (2*beta) 1

/-- Uniform amplitude-error envelope as a function of the normalized gap. -/
def tolerance (g : ℝ) := Truncation.error 2 (2*max 1 (2*beta)*max 1 1) g

/-- The logarithmic power for the bump in (85) is twelve. -/
def threshold (g : ℝ) := factor*(g⁻¹)^2*|Real.log g|^(12:ℕ)

/-- The constant is strictly positive. -/
theorem factor_pos : 0 < factor := Branch.timeConstant_pos _ _ _

/-- The failure amplitude vanishes in the small normalized gap limit. -/
theorem tolerance_limit : Tendsto tolerance (𝓝[>] 0) (𝓝 0) :=
  Truncation.error_tendsto _ _

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]

omit [Nontrivial H] in
/-- A norm error for the transported projection gives the corresponding amplitude error. -/
theorem branch_error (D : Branch H) {v : H} (hv : ‖v‖ = 1)
    (he : D.H 0 v = D.energy 0 • v)
    (ht : ‖Evolution.transport D.H T (D.P 0) 1-D.P 1‖ ≤ ε) :
    let u := Evolution.state D.H T v 1
    ‖D.P 1 u-u‖ ≤ ε := by
  let u := Evolution.state D.H T v 1
  have hh (s : ℝ) := (D.isolated s).hermitian
  have hi : D.P 0 v = v := ((D.isolated 0).fixes_iff v).mpr he
  have hx : Evolution.transport D.H T (D.P 0) 1 u = u :=
    Evolution.transport_state D.smooth.continuous hh hi T 1
  have hn : ‖u‖ = 1 := (Evolution.state_norm D.smooth.continuous hh T v 1).trans hv
  have h := (Evolution.transport D.H T (D.P 0) 1-D.P 1).le_opNorm u
  rw [_root_.sub_apply,hx,hn,mul_one,norm_sub_rev] at h
  exact h.trans ht

/-- The order-two bump drives arbitrary normalized endpoints. All assumptions of the
switching theorem are supplied by the fixed profile and the physical spectral separation. -/
theorem switched (A B : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hg : 0 < g)
    (hgap : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ _root_.spectrum ℝ (path A B t),
      x ≠ groundEnergy (path A B t) → groundEnergy (path A B t)+g ≤ x)
    (hL : 1 ≤ -Real.log g) (ht : threshold g ≤ T)
    {v : H} (hv : ‖v‖ = 1) (he : A v = groundEnergy A • v) :
    let u := Evolution.state (path A B) T v 1
    ‖proj B (groundEnergy B) u-u‖ ≤ tolerance g := by
  let D := Branch.ground (path A B) g (smooth_path A B).1 (smooth_path A B).2
    (fun t _ => hermitian_path A B hA hB t) hg hgap
  have hh : D.expansion.IsGevrey 2 (2*beta) 1 := ground_gevrey A B ha hb hA hB hg hgap
  have ht' : Branch.timeConstant 2 (2*beta) 1 * (D.gap⁻¹)^2 *
      |Real.log D.gap|^(6*(2:ℝ)) ≤ T := by
    change factor*(g⁻¹)^2*|Real.log g|^(6*(2:ℝ)) ≤ T
    rw [show (6:ℝ)*2 = (↑(12:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact ht
  have h₀ : D.H 0 v = D.energy 0 • v := by
    change path A B 0 v = groundEnergy (path A B 0) • v
    rw [(interpolation A B).2.1]
    exact he
  have hw : D.P 1 = proj B (groundEnergy B) := by
    change proj (path A B 1) (groundEnergy (path A B 1)) = _
    rw [(interpolation A B).2.2]
  have hu := branch_error D hv h₀
    (D.projection_error (by norm_num : (1:ℝ) ≤ 2) hh hL ht' (right_mem_Icc.mpr zero_le_one))
  rw [hw] at hu
  exact hu

end Smooth

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
