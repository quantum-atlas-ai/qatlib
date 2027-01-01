/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Gap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.FullTime
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Line
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearIsolation
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearGuarantee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical linear path with the true minimum gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T : ℝ} {p : ℕ}

/-- Constant derivative of the unscaled complex sector Hamiltonian. -/
def velocity (n : ℕ) := lift (bushHP n)-lift (bushH0Lam n 1)

/-- The unmodified Hamiltonian agrees with its affine expression. -/
theorem affine (n : ℕ) (s : ℝ) :
    lift (bushH0Lam n 1)+s • velocity n = lift (bushHLam n 1 s) := by
  have he : bushHLam n 1 s = bushH0Lam n 1+s • (bushHP n-bushH0Lam n 1) := by
    ext i j
    simp only [bushHLam,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  rw [he,lift_add,lift_scale,lift_sub,velocity]

/-- A physical path, certified using the actual minimum over all interpolation parameters. -/
def path (n : ℕ) : Data (Sector n) where
  A := lift (bushH0Lam n 1)
  B := velocity n
  g := bushGap n
  self := fun s => by rw [affine];exact lift_self (bushHLam_isHermitian _ _ _)
  isolated := by
    intro s hs
    rw [affine]
    apply isolate (bushHLam_isHermitian _ _ _) (size n) (original_bush_positive n)
    rw [← minimum_eq]
    exact minimum_le n 1 hs

/-- Equality of the path with the sector generator used in the physical dynamics. -/
theorem path_eq (n : ℕ) (s : ℝ) : (path n).H s = generator n 1 s := affine n s

/-- A linear norm bound retaining the full strength at the distinguished bit. -/
theorem velocity_bound (hn : 1 ≤ n) : ‖velocity n‖ ≤ 3*N n := by
  have hr := norm_bound (bushH0Lam_isHermitian n 1)
    (by unfold strength;positivity) (driver_range zero_le_one)
  have hp := norm_bound (bushHP_isHermitian n) (Nat.cast_nonneg n) (problem_range hn)
  unfold velocity
  apply (norm_sub_le _ _).trans
  unfold strength at hr
  unfold N
  linarith only [hr,hp]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
