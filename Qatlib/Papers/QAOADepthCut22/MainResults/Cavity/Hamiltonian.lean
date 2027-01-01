/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.PairDensity
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Readout
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The SK Hamiltonian on the actual alternating circuit

Use one real coupling for each unordered pair of vertices. Extract
its contribution to the phase in the path sum without assigning a
distribution to the couplings yet.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message Circuit

variable {p n : ℕ}

/-- Eq. (6.1). Each basis string is interpreted as a spin assignment. -/
def cost (J : Bond n → ℝ) (x : Fin n → Bool) : ℝ :=
  (∑ e, J e * onPair sgn x e) / Real.sqrt n

/-- The normalized expected energy of a single instance under the Born law. -/
def instanceEnergy (β γ : Fin p → ℝ) (J : Bond n → ℝ) : ℝ :=
  ∑ x, probability β γ (cost J) x * (cost J x / n)

theorem born (β γ : Fin p → ℝ) (J : Bond n → ℝ) :
    (instanceEnergy β γ J : ℂ) =
      expectation β γ (cost J) (fun x => (cost J x:ℂ) / n) := by
  simp only [instanceEnergy,expectation_born,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]

variable (γ : Fin p → ℝ) (z : Fin n → Bits p)

/-- Real phase of edge e before multiplication by its coupling. -/
def angle (e : Bond n) := onPair (dot (Gamma γ)) z e / Real.sqrt n

theorem edge_angle (J : Bond n → ℝ) :
    pathAngle γ (cost J) z = ∑ e, angle γ z e * J e := by
  simp only [pathAngle,cost,slice,onPair,angle,dot,Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Unscaled single-edge complex phase. -/
def single (x y : ℝ) := Complex.exp ((x:ℂ)*y*Complex.I)

theorem edge_phase (J : Bond n → ℝ) :
    pathPhase γ (cost J) z = ∏ e, single (angle γ z e) (J e) := by
  rw [pathPhase,edge_angle,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  exact Finset.prod_congr rfl fun e _ => by
    rw [Complex.ofReal_mul,mul_comm Complex.I,single]

/-- Multiply the marked interaction by the coupling and its scale.
All other interactions remain ordinary phases. -/
def sample (e d : Bond n) (y : ℝ) :=
  (if d = e then (Real.sqrt n:ℂ)*y else 1) * single (angle γ z d) y

theorem sample_prod (e : Bond n) (J : Bond n → ℝ) :
    ∏ d, sample γ z e d (J d) = ((Real.sqrt n:ℂ)*J e)*pathPhase γ (cost J) z := by
  rw [edge_phase]
  simp only [sample,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
