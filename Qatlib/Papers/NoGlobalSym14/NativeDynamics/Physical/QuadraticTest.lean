/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Shapes
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.CellWave
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All-time probability bounds from a quadratic in the Hamiltonian

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Envelope

variable {V : Type} [Fintype V] [DecidableEq V] {a b c D : ℝ}

variable {H : Matrix V V ℂ}

/-- A real quadratic applied to a physical state. -/
def quad (H : Matrix V V ℂ) (a b c : ℝ) (x : EuclideanSpace ℂ V) :=
  (a:ℂ) • x + (b:ℂ) • op H x + (c:ℂ) • op H (op H x)

/-- The polynomial commutes with the continuous-time walk. -/
theorem commute (H : Matrix V V ℂ) (a b c t : ℝ) (x : EuclideanSpace ℂ V) :
    quad H a b c (walk H t x) = walk H t (quad H a b c x) := by
  simp only [quad,commute_walk,map_add,map_smul]

/-- Real coefficients give a Hermitian test on both sides of the inner product. -/
theorem dual (hh : H.IsHermitian) (a b c : ℝ) (x y : EuclideanSpace ℂ V) :
    ⟪quad H a b c x,y⟫_ℂ = ⟪x,quad H a b c y⟫_ℂ := by
  simp only [quad,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,test_hermitian hh]

/-- If a real quadratic sends x to a multiple of the mark, the two
test norms bound success uniformly in time by Cauchy–Schwarz. -/
theorem bound (hh : H.IsHermitian) (w : V) (x y : EuclideanSpace ℂ V)
    (h : quad H a b c x = (D:ℂ) • ket w) (t : ℝ) :
    D^2 * ‖walk H t y w‖^2 ≤ ‖x‖^2 * ‖quad H a b c y‖^2 := by
  have e := dual hh a b c x (walk H t y)
  rw [h,inner_smul_left,Complex.conj_ofReal,Spectrum.read_at,commute] at e
  have hp := norm_inner_le_norm (𝕜 := ℂ) x (walk H t (quad H a b c y))
  rw [← e,norm_mul,Complex.norm_real,Real.norm_eq_abs,walk_norm hh] at hp
  have hsq := pow_le_pow_left₀ (by positivity) hp 2
  rwa [mul_pow,sq_abs,mul_pow] at hsq

end Envelope

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
