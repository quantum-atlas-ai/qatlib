/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.DirectedMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entrywise perturbation of the two three-color Hamiltonians

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

namespace Directed

/-- Scaled correction on all three colors. The middle coordinate is
the large blue class, the last the yellow class. -/
def correction (k : ℕ) (r w : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a := (r:ℂ)*((k:ℂ)-1)
  let c := (r:ℂ)*((k:ℂ)+1)
  !![a,(w:ℂ),c; (w:ℂ),-(r:ℂ)*2*k,(w:ℂ); c,(w:ℂ),a]

/-- The yellow and red widths agree, so both couplings to the blue
class have the same coefficient. -/
def coefficient (m k : ℕ) := ρ m * Real.sqrt ((k:ℝ)*(m-2*k:ℕ))

/-- The exact sum of the leading part and the size-dependent correction. -/
theorem expansion (hm : 0 < m) (hk : 2*k ≤ m) (β : ℝ) :
    (data m k).reduced (β/m) =
      primary β + (-(β:ℂ)*(ρ m:ℂ)) • correction k (ρ m) (coefficient m k) := by
  have hs : (m:ℂ)*(ρ m:ℂ)^2 = 1 := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
      Complex.ofReal_one] using congrArg Complex.ofReal (rho_square hm)
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Diagram.reduced,exact_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [three,correction,coefficient,primary,data,oracle,flag,Nat.cast_sub hk]
  all_goals
    field_simp
    grind

/-- The scaled coupling approaches √k for each fixed k. -/
theorem coefficient_limit (k : ℕ) :
    Tendsto (fun m => coefficient m k) atTop (𝓝 (Real.sqrt k)) := by
  have ht := tendsto_natCast_atTop_atTop.const_div_atTop (2*(k:ℝ))
  have hi := ((ht.const_sub 1).const_mul (k:ℝ)).sqrt
  rw [sub_zero,mul_one] at hi
  apply hi.congr'
  filter_upwards [eventually_ge_atTop (2*k),eventually_gt_atTop 0] with m hk hm
  rw [coefficient,ρ,inv_mul_eq_div,← Real.sqrt_div (by positivity)]
  congr 1
  rw [Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

end Directed

end Qatlib.Papers.WongMultimark16.Search.Physical
