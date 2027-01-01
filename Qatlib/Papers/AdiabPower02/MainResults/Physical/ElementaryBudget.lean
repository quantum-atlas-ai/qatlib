/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.PrecisionBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite-alphabet simulation theorem with explicit classical inputs

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

/-- Full clean-input error, retaining the phase of the target operator.
The gate count includes the work reversal and uses no data-register phase oracle. -/
def Feasible (m c d : ℕ) (h f : Reg n → ℝ) (T ε : ℝ) (r : ℕ) :=
  ∃ (p : List (Gate n m)) (A : Matrix (Reg n) (Reg n) ℂ),
    (p.length:ℝ) ≤ r*(2*n+2*((c:ℝ)+d)+18*(2*(16*Real.pi*r/ε+2))^5) ∧
    execute p ∈ unitaryGroup (Basis n m) ℂ ∧ Clean p A ∧ A ∈ unitaryGroup (Reg n) ℂ ∧
    ‖execute p * embed n m - embed n m * target h f T‖ ≤ ε

/-- The second half of the error budget is assigned to the ideal product formula. -/
theorem compile {h f : Reg n → ℝ} {c d : ℕ} (he : 0 < ε)
    (hi : Inputs m (width r ε) c d h f T r)
    (hs : ‖target h f T - (adiabaticGateWord h f T r r).prod‖ ≤ ε/2) :
    Feasible m c d h f T ε r := by
  obtain ⟨p,A,hp,hu,hc,ha,ht⟩ := physical (by unfold width; omega) hi hs
  exact ⟨p,A,(Nat.cast_le.mpr hp).trans (polynomial _ _ _ _ he),hu,hc,ha,
    ht.trans (by linarith [accumulated r he])⟩

/-- General norm-sensitive simulation. This form covers larger drivers,
with their actual size explicitly present in the number of steps. -/
theorem general (h f : Reg n → ℝ) (ht : 0 < T) (he : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧
      (r:ℝ) ≤ (T * ‖costHamiltonian f - initialHamiltonian h‖ +
        T^2*‖initialHamiltonian h‖*‖costHamiltonian f‖)/(ε/2) + 1 ∧
      ∀ m c d, Inputs m (width r ε) c d h f T r → Feasible m c d h f T ε r := by
  obtain ⟨r,hr,hs,_,hw⟩ := adiabaticGateWord_budget h f ht (half_pos he)
  exact ⟨r,hr,hs,fun _ _ _ h => compile he h hw⟩

/-- Theorem 1 with the driver bound used in the proof and a classical
evaluation interface. A fixed tolerance yields the stated step scale.
Polynomial-size angle networks give a polynomial-size elementary circuit. -/
theorem theorem_one (h f : Reg n → ℝ) {K : ℝ} (hn : 1 ≤ n) (ht : 1 ≤ T)
    (hK : 0 ≤ K) (he : 0 < ε) (hh : ∀ x, |h x| ≤ n)
    (hf : ∀ x, |f x| ≤ K*(n:ℝ)^k) :
    ∃ r : ℕ, 0 < r ∧ (r:ℝ) ≤ T^2*(1+2*K)*(n:ℝ)^(k+1)/(ε/2)+1 ∧
      (adiabaticGateWord h f T r r).length = 4*r ∧
      (2:ℝ)^width r ε ≤ 2*(16*Real.pi*r/ε+2) ∧
      ∀ m c d, Inputs m (width r ε) c d h f T r → Feasible m c d h f T ε r := by
  obtain ⟨r,hr,hs,hl,hw⟩ :=
    adiabaticGateWord_polynomial_budget h f hn ht hK (half_pos he) hh hf
  exact ⟨r,hr,hs,hl,(grid_size r he).2,fun _ _ _ h => compile he h hw⟩

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
