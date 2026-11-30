/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QWeakness97.MainResults.PermutationBitQuery
import Mathlib.Tactic.NormNum

/-!
# Forward bit queries on a two-bit transposition

The fixed endpoints disagree on the first bit of the preimage of zero. A query
inside the edited scope distinguishes their answer registers. A query at an
unchanged input has zero hybrid charge and cannot distinguish the endpoints.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.PermutationBitQuery

open Qatlib.Concepts.CircuitLang.XorOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QWeakness97.MainResults.PermCoupling
open Qatlib.Papers.QWeakness97.MainResults
open scoped Classical BigOperators

private def x₀ : Addr 2 := fun _ => false
private def x₁ : Addr 2 := fun i => i == 0
private def x₂ : Addr 2 := fun _ => true

/-- The final address bit selects which forward output bit to read. -/
private def decode (q : Addr 3) : Option (Addr 2 × Fin 2) :=
  some (fun i => q i.castSucc, if q 2 then 1 else 0)

private def idPerm : Equiv.Perm (Addr 2) := Equiv.refl _
private def transposition : Equiv.Perm (Addr 2) := Equiv.swap x₀ x₁
private def work : Fin 1 → Bool := fun _ => true

/-- The same address and workspace acquire different answer bits at an edited input. -/
example :
    let q : OReg 3 1 := ((fun _ => false), false, work)
    ApplyGate (xorOracle (permutationBit decode idPerm)) (Ket q) = Ket q ∧
    ApplyGate (xorOracle (permutationBit decode transposition)) (Ket q) =
      Ket (q.1, true, q.2.2) := by
  dsimp only
  constructor <;> change Matrix.mulVec _ _ = _ <;> rw [xorOracle_ket] <;> congr 1

/-- A normalized seed can take one actual query while putting zero mass on the edit scope. -/
example :
    let q : OReg 3 1 := ((fun _ => true), false, work)
    let ψ := Ket q
    let U : ℕ → Matrix (OReg 3 1) (OReg 3 1) ℂ := fun _ => 1
    let S : Finset (OReg 3 1) := {q}
    (transposition.symm x₀ 0 = true ∧
      MeasureProb (permutationBitRun decode (fun _ => transposition) U ψ 1) S < 2 / 3) ∨
    (idPerm.symm x₀ 0 = false ∧
      1 / 3 < MeasureProb (permutationBitRun decode (fun _ => idPerm) U ψ 1) S) := by
  dsimp only
  apply fixed_endpoints_not_both_bounded_error decode transposition idPerm _
  · intro k
    exact one_mem _
  · exact normalized_ket _
  · simp [transposition, x₁]
  · rfl
  · have ha : x₂ ≠ x₀ := by decide
    have hb : x₂ ≠ x₁ := by decide
    have hfixed : transposition x₂ = idPerm x₂ :=
      Equiv.swap_apply_of_ne_of_ne ha hb
    have hq : ((fun _ => true), false, work) ∉
        permutationQueryScope decode (differSet transposition idPerm) := by
      simp only [permutationQueryScope, Finset.mem_filter, Finset.mem_univ, true_and]
      change ¬ decide (x₂ ∈ differSet transposition idPerm) = true
      simp [differSet, hfixed]
    have hm : MeasureProb (Ket ((fun _ => true), false, work))
        (permutationQueryScope decode (differSet transposition idPerm)) = 0 := by
      unfold MeasureProb
      apply Finset.sum_eq_zero
      intro z hz
      have hne : z ≠ ((fun _ => true), false, work) := fun h => hq (h ▸ hz)
      simp [BornProb, Qatlib.Foundations.PureStateMath.Ket, hne]
    simp [permutationBitRun, hm]

#print axioms permutation_bit_run_hybrid
#print axioms fixed_endpoints_not_both_bounded_error

end QatlibTests.PermutationBitQuery
