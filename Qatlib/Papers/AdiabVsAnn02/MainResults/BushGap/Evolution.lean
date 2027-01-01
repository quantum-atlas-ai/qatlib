/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Ket
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Endpoints
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeEvolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unitary evolution of the weak-root bush

We use the ordered propagator of the physical matrix of Eq. (49), with
uniform initial amplitudes. The physical time t and normalized interpolation
parameter s = t/T give the same trajectory.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults
open scoped Matrix.Norms.L2Operator

/-- Complex state space of the root and the n+1 ordinary-bit weights. -/
abbrev Sector (n : ℕ) := EuclideanSpace ℂ (Site n)

/-- The complex self-adjoint generator of the symmetric dynamics. -/
def generator (n : ℕ) (d s : ℝ) := lift (bushHLam n d s)

/-- Uniform initial state, evolved to parameter s in total time T. -/
def run (n : ℕ) (d T : ℝ) :=
  Evolution.state (generator n d) T (ket (uniform n))

/-- The same state as a function of physical time t. -/
def physical (n : ℕ) (d T t : ℝ) := run n d T (t/T)

/-- Affine interpolation is continuous at every parameter. -/
theorem generator_continuous (n : ℕ) (d : ℝ) : Continuous (generator n d) := by
  unfold generator bushHLam
  simp only [lift_add,lift_scale]
  fun_prop

/-- The uniform complex input has Euclidean norm one. -/
theorem run_unit (n : ℕ) (d T s : ℝ) : ‖run n d T s‖ = 1 := by
  rw [run,Evolution.state_norm (generator_continuous _ _)
    (fun t => lift_self (bushHLam_isHermitian _ _ _)),ket_unit (uniform_unit n)]

/-- The evolution starts in the uniform state, satisfies the
Schrödinger equation in physical time, and stays normalized. -/
theorem execution (n : ℕ) (d : ℝ) {T : ℝ} (hT : 0 < T) :
    physical n d T 0 = ket (uniform n) ∧
      (∀ t, HasDerivAt (physical n d T)
        ((-Complex.I) • generator n d (t/T) (physical n d T t)) t) ∧
      ∀ t, ‖physical n d T t‖ = 1 := by
  refine ⟨?_,fun t => ?_,fun t => run_unit n d T (t/T)⟩
  · rw [physical,zero_div,run,Evolution.state_initial (generator_continuous _ _)]
  · have h := (Evolution.state_derivative (generator_continuous n d) T (ket (uniform n)) (t/T)).scomp t
      ((hasDerivAt_id' t).div_const T)
    have he : ((1/T:ℝ):ℂ)*(-Complex.I*(T:ℂ)) = -Complex.I := by
      push_cast
      have hn : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp
    rw [← Complex.coe_smul,smul_smul,he] at h
    exact h

/-- In normalized time the state travels at speed at most 2nT. -/
theorem motion (hn : 1 ≤ n) (hd : 0 ≤ d) (hu : strength n d ≤ n)
    {T t : ℝ} (hT : 0 < T) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖run n d T t-run n d T s‖ ≤ 2*n*T*|t-s| := by
  let f (r : ℝ) := (-Complex.I*(T:ℂ)) • generator n d r (run n d T r)
  have hv (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : ‖f r‖ ≤ 2*n*T := by
    unfold f
    rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,mul_comm]
    have h := (generator n d r).le_of_opNorm_le (path_norm hn hd hu hr) (run n d T r)
    rw [run_unit,mul_one] at h
    exact mul_le_mul_of_nonneg_right h hT.le
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := run n d T) (f' := f)
    (fun r _ => (Evolution.state_derivative (generator_continuous n d) T
      (ket (uniform n)) r).hasDerivWithinAt) hv hs ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
