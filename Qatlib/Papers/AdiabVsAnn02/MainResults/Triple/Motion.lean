/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual unitary motion and its speed on the symmetric sector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults
open scoped Matrix.Norms.L2Operator

/-- The physical weight coordinates for the n+1 dimensional symmetric sector. -/
abbrev Sector (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

/-- The cubic Hamiltonian in complex Euclidean coordinates. -/
def generator (q n : ℕ) (s : ℝ) := lift (symH q n s)

/-- Ordered evolution in normalized time with the actual uniform input. -/
def run (q n : ℕ) (T : ℝ) := Evolution.state (generator q n) T (QuantumSpike.initial n)

/-- Continuity is inherited from the linear interpolation. -/
theorem continuous_generator (q n : ℕ) : Continuous (generator q n) :=
  WeightSector.continuous_small n (cost13 q n) (Nat.choose (n-1) 2)

/-- The evolved state has norm one at every time. -/
theorem run_unit (q n : ℕ) (T s : ℝ) : ‖run q n T s‖ = 1 := by
  rw [run,Evolution.state_norm (continuous_generator _ _)
    (fun t => lift_self (symH_isHermitian _ _ _)),QuantumSpike.initial_norm]

/-- In normalized time the speed is at most (q+2)n³T. -/
theorem motion (hq : 3 ≤ q) (hn : 4 ≤ n)
    {T t : ℝ} (hT : 0 < T) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖run q n T t-run q n T s‖ ≤ sizeBound q n*T*|t-s| := by
  let f (r : ℝ) := (-Complex.I*(T:ℂ)) • generator q n r (run q n T r)
  have hv (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : ‖f r‖ ≤ sizeBound q n*T := by
    unfold f
    rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,mul_comm]
    have h := (generator q n r).le_of_opNorm_le (path_norm hq hn hr) (run q n T r)
    rw [run_unit,mul_one] at h
    exact mul_le_mul_of_nonneg_right h hT.le
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := run q n T) (f' := f)
    (fun r _ => (Evolution.state_derivative (continuous_generator q n) T
      (QuantumSpike.initial n) r).hasDerivWithinAt) hv hs ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
