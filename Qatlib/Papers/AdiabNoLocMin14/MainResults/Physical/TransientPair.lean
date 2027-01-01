/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TransientLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonreal eigenvalue survives in a zero-mass block

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical


open Chain

namespace Transient

/-- A nonreal cube root of unity. -/
def omega3 : ℂ := (-1+Real.sqrt 3*Complex.I)/2

/-- Its quadratic equation avoids any rounding of the spectral example. -/
theorem quadratic : omega3^2+omega3+1 = 0 := by
  have hr : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold omega3
  linear_combination (Complex.I^2/4)*hr + (3/4)*Complex.I_sq

/-- Eigenvector supported entirely inside the transient block. -/
def oscillation : Fin 4 → ℂ := ![0,1,omega3,omega3^2]

/-- The lifted transition matrix has an eigenvalue off the real axis. -/
theorem nonreal :
    oscillation ≠ 0 ∧ (omega3/2).im ≠ 0 ∧
      liftReal transition *ᵥ oscillation = (omega3/2) • oscillation := by
  have hc : omega3^3 = 1 := by linear_combination (omega3-1)*quadratic
  refine ⟨?_,?_,?_⟩
  · intro he
    simpa [oscillation] using congrFun he 1
  · norm_num [omega3,Complex.div_ofNat_im]
  · funext i
    fin_cases i <;> norm_num [liftReal,transition,mulVec,dotProduct,oscillation,
      Fin.sum_univ_succ,point,turn]
    all_goals ring_nf
    all_goals rw [hc]
    all_goals ring

/-- Common convergence and detailed balance as printed do not ensure real
eigenvalues, or any positive denominator in (19). -/
theorem counterexample :
    Stochastic transition ∧ Common transition point ∧ Reversible transition point ∧
    (∀ S : Finset (Fin 4), min (∑ i ∈ S, point i) (∑ i ∈ Sᶜ, point i) = 0) ∧
    ∃ (z : ℂ) (v : Fin 4 → ℂ), z.im ≠ 0 ∧ v ≠ 0 ∧ liftReal transition *ᵥ v = z • v :=
  ⟨stochastic,converges,reversible,no_cut,_,_,nonreal.2.1,nonreal.1,nonreal.2.2⟩

end Transient

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
