/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexCentered
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From centered equations to a finite-time physical transfer

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

variable {U V W : Vec m} {K : ℝ}

/-- Residual estimate with a possible mismatch between the natural
coupling γr and the coupling δ used to choose the stopping time. -/
theorem physical_error (u : Vertex m) (hg : 0 ≤ γ) (hb : γ*b = 1)
    (hs : ‖centered u b U - (r:ℂ) • V‖ ≤ ε) (hv : ‖V‖ ≤ K) (δ : ℝ) :
    ‖op (search u γ) U - (energy m γ:ℂ) • U + (δ:ℂ) • V‖ ≤
      γ*ε + |δ-γ*r| * K := by
  rw [shift _ _ hb]
  have he : (-(γ:ℂ)) • centered u b U + (δ:ℂ) • V =
      (-(γ:ℂ)) • (centered u b U - (r:ℂ) • V) + ((δ-γ*r:ℝ):ℂ) • V := by
    push_cast
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg,
    norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left hs hg)
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

/-- Phase of a completed exchange at the specified center. -/
def turn (m : ℕ) (γ t : ℝ) := phase (energy m γ) t * Complex.I

/-- Every turn factor has unit norm. -/
theorem turn_norm (m : ℕ) (γ t : ℝ) : ‖turn m γ t‖ = 1 := by
  rw [turn,norm_mul,phase_norm,Complex.norm_I,one_mul]

/-- Resonant transfer of a pair of approximate modes. -/
theorem resonant (u : Vertex m) (hg : 0 ≤ γ) (hb : γ*b = 1)
    (ht : 0 ≤ t) (hd : δ*t = Real.pi/2)
    (hu : ‖U‖ ≤ K) (hv : ‖V‖ ≤ K)
    (hs : ‖centered u b U - (r:ℂ) • V‖ ≤ ε)
    (hs' : ‖centered u b V - (r:ℂ) • U‖ ≤ ε) :
    ‖walk (search u γ) t U - turn m γ t • V‖ ≤ 2*t*(γ*ε + |δ-γ*r| * K) :=
  exchange (hermitian _ _) ht hd (physical_error u hg hb hs hv δ)
    (physical_error u hg hb hs' hu δ)

/-- Transport a finite error to a new endpoint. -/
theorem endpoint (γ t : ℝ)
    (h : ‖U - turn m γ t • V‖ ≤ ε) (hv : ‖V-W‖ ≤ d) :
    ‖U - turn m γ t • W‖ ≤ ε+d := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (turn m γ t • V) _).trans (add_le_add h ?_)
  rwa [← smul_sub,norm_smul,turn_norm,one_mul]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
