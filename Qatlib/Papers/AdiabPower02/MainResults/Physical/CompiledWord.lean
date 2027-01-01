/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CompiledStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform gate count and error for the entire right-sampled program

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

variable {h f : Reg n → ℝ} {c d : ℕ}

/-- The two families of classical evaluations required by the actual samples. -/
def Inputs (m b c d : ℕ) (h f : Reg n → ℝ) (T : ℝ) (r : ℕ) :=
  ∀ k < r, Available m b c h (leftTime T r k) ∧ Available m b d f (rightTime T r k)

/-- Gate count for the whole word. -/
def count (n r b c d : ℕ) := r * (2*n + charge b c + charge b d)

/-- Induction over partial words reuses the same m work wires at every step. -/
theorem compile_all (hb : 0 < b) (hc : Inputs m b c d h f T r) (hk : k ≤ r) :
    Implements m (adiabaticGateWord h f T r k).prod (count n k b c d)
      ((k:ℝ)*(8*Real.pi/2^b)) := by
  induction k with
  | zero =>
    simp only [adiabaticGateWord,List.prod_nil,count,Nat.cast_zero,zero_mul]
    exact empty _ _
  | succ k ih =>
    obtain ⟨h1,h2⟩ := hc k hk
    have h3 := (ih (by omega)).seq (one hb h1 h2)
    rw [next,count,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*_)]
    exact h3

/-- The exact time-ordered operator from Theorem 1, before either approximation. -/
def target (h f : Reg n → ℝ) (T : ℝ) :=
  Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution.orderedEvolution
    (fun u => Complex.I • ((1-u/T) • initialHamiltonian h + (u/T) • costHamiltonian f)) 0 T

/-- Operator error at arbitrary precision and slice count, before fixing tolerances.
The interference estimate is taken on the whole clean input subspace. -/
theorem physical (hb : 0 < b) (hc : Inputs m b c d h f T r)
    (he : ‖target h f T - (adiabaticGateWord h f T r r).prod‖ ≤ δ) :
    ∃ (p : List (Gate n m)) (A : Matrix (Reg n) (Reg n) ℂ),
      p.length ≤ count n r b c d ∧ execute p ∈ unitaryGroup (Basis n m) ℂ ∧
      Clean p A ∧ A ∈ unitaryGroup (Reg n) ℂ ∧
      ‖execute p * embed n m - embed n m * target h f T‖ ≤ δ + r*(8*Real.pi/2^b) := by
  obtain ⟨p,A,hl,hp,ha,_,hs⟩ := compile_all hb hc le_rfl
  refine ⟨p,A,hl,legal _,hp,ha,?_⟩
  rw [hp.error,norm_sub_rev]
  have hi := dist_triangle (target h f T) (adiabaticGateWord h f T r r).prod A
  simp only [dist_eq_norm] at hi
  exact hi.trans (add_le_add he ((norm_sub_rev _ _).le.trans hs))

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
