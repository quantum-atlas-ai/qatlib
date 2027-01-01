/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The price of a query and the conservation law for a measurement

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ}

/-- The per-query progress condition derived below from the physical
oracle action. The workspace and reference columns are unrestricted. -/
def OneCall (O : Fin n → Operator d) : Prop :=
  ∀ (S : Finset (Fin n)) (A : Fin n → Operator d),
    coherence S A ≤ coherence S (fun x => O x * A x) +
      2*Real.sqrt (S.card-1:ℕ) * total S A

/-- One response bit in the phase basis can only flip the sign
corresponding to its address. A workspace coordinate may be idle. -/
def SignAction (O : Fin n → Operator d) : Prop :=
  ∀ i : Fin d, (∀ x (B : Operator d) j, (O x * B) i j = B i j) ∨
    ∃ a : Fin n, ∀ x (B : Operator d) j, (O x * B) i j =
      if x=a then -B i j else B i j

/-- Expand the mass sum by physical coordinates and reference columns. -/
theorem sum_mass (S : Finset (Fin n)) (A : Fin n → Operator d) :
    total S A = ∑ i, ∑ j, ∑ x ∈ S, ‖A x i j‖^2 := by
  simp only [total,entries]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

/-- Summed coherence loss at a physical sign query. Any subset
of the labels may be chosen for the lower-bound argument. -/
theorem sign_call {O : Fin n → Operator d} (h : SignAction O) : OneCall O := by
  intro S A
  rw [coherence,coherence,entries,entries,sum_mass]
  simp only [Matrix.sum_apply,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases h i with he|⟨a,ha⟩
  · simp only [he]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [ha]
    rw [← Finset.mul_sum]
    exact one_sign S (fun x => A x i j) a

/-- Coherence is preserved by an input-independent unitary. -/
theorem coherent_gate {G : Operator d} (hg : G ∈ unitaryGroup (Fin d) ℂ)
    (S : Finset (Fin n)) (A : Fin n → Operator d) :
    coherence S (fun x => G*A x) = coherence S A := by
  rw [coherence,coherence,← Finset.mul_sum,gate hg]

/-- The sum of child coherences at a measurement is the parent
coherence. Thus no measurement term is charged as a query. -/
theorem coherent_split {s : ℕ} {K : Fin s → Operator d} (hk : ∑ i, (K i)ᴴ * K i = 1)
    (S : Finset (Fin n)) (A : Fin n → Operator d) :
    ∑ i, coherence S (fun x => K i*A x) = coherence S A := by
  simp only [coherence,← Finset.mul_sum]
  exact split hk _

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
