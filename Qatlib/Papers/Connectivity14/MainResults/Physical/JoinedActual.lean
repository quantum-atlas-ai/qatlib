/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedLaplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite success guarantee for both conventions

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

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- Born probability at the marked vertex of the physical graph. -/
def success (H : Matrix (Vertex m) (Vertex m) ℂ) (i : Fin m) :=
  ‖walk H (time m) (start m) (false,i)‖^2

/-- The actual marked probabilities differ from one half by at most
6π/m. The bound is uniform in all choices of the two distinct labels. -/
theorem actual (h : i ≠ j) :
    |success (adjacencySearch j i) i - 1/2| ≤ 6*Real.pi/(m:ℝ) ∧
    |success (laplacianSearch j i) i - 1/2| ≤ 6*Real.pi/(m:ℝ) := by
  constructor
  · rw [adjacency_eq]
    exact peak h (by norm_num : |(0:ℝ)| ≤ 1)
  · unfold success
    rw [shift_phase _ (((m:ℝ)-1)/m),laplacian_eq,PiLp.smul_apply,norm_smul,phase_norm,one_mul]
    exact peak h (by norm_num : |(1:ℝ)| ≤ 1)

/-- The number of vertices N determines the stated time π√(N/2)/2. -/
theorem elapsed (m : ℕ) :
    time m = Real.pi/2 * Real.sqrt ((Fintype.card (Vertex m):ℝ)/2) := by
  rw [time,card,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
