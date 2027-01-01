/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.SearchLevels
public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchWorkload
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The inverse-gap schedule drives the actual bit register

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.LocAdiabSrch01.MainResults
open Qatlib.Papers.LocAdiabSrch01.MainResults.GapSchedule
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
variable {N n : ℕ} {s ε : ℝ}
open Qatlib.Papers.AdiabaticFail05.MainResults

namespace Lookup

/-- The source run in the original bit-string ordering. -/
def trajectory (u : Reg n) (σ : ℝ → ℝ) (t : ℝ) : QState (Reg n) :=
  fun x => Search.run (labels n u) σ t (labels n x)

/-- Evolution of each amplitude commutes with the relabeling. -/
theorem action (u : Reg n) (r : ℝ) (v : QState (Fin (2^n))) (x : Reg n) :
    (matrix u r *ᵥ (v ∘ labels n)) x =
      (Search.hamiltonian (labels n u) r *ᵥ v) (labels n x) := by
  rw [label_eq]
  exact (labels n).sum_comp (fun i =>
    Search.hamiltonian (labels n u) r (labels n x) i * v i)

/-- The full register solves the stated initial value problem for every continuous clock. -/
theorem solves (u : Reg n) {σ : ℝ → ℝ} (h : Continuous σ) (T : ℝ) :
    Evolves (fun t => matrix u (σ t)) (trajectory u σ) T ∧
    trajectory u σ 0 = Uniform (Reg n) := by
  obtain ⟨hr,h0⟩ := Search.run_solves (labels n u) h T
  refine ⟨⟨continuousOn_pi.mpr fun x => continuousOn_pi.mp hr.continuous (labels n x), ?_⟩,
    ?_⟩
  · intro t ht
    apply hasDerivAt_pi.mpr
    intro x
    change HasDerivAt (fun y => Search.run (labels n u) σ y (labels n x))
      ((-Complex.I) • (matrix u (σ t) *ᵥ (Search.run (labels n u) σ t ∘ labels n)) x) t
    rw [action]
    exact hasDerivAt_pi.mp (hr.equation t ht) (labels n x)
  · funext x
    unfold trajectory
    rw [h0]
    simp [Uniform]

/-- The integral of the physical inverse squared gap agrees with the
closed formula used by the paper. -/
theorem integral (hn : 0 < n) (u : Reg n) :
    (∫ r in (0:ℝ)..1, 1 / (Levels.separation (self_adjoint u r)) ^ 2) =
      ∫ r in (0:ℝ)..1, 1 / (searchGap (2^n : ℕ) r) ^ 2 := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact fun r hr => congrArg (fun x : ℝ => 1 / x ^ 2) (energies hn u hr).2.2

/-- The elapsed physical time is exactly the delay integral divided by the clock rate. -/
theorem time (hn : 0 < n) (u : Reg n) (ε : ℝ) :
    localAdiabaticTime ε (2^n : ℕ) =
      (∫ r in (0:ℝ)..1, 1 / (Levels.separation (self_adjoint u r)) ^ 2) / ε := by
  have hN : (1 : ℕ) < 2^n := Nat.one_lt_pow (by omega) (by norm_num)
  have hR : (1:ℝ) < (↑(2^n : ℕ) : ℝ) := by exact_mod_cast hN
  rw [integral hn, delayIntegral_eq hR, localAdiabaticTime]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Lookup

end Qatlib.Papers.AdiabPower02.MainResults.Physical
