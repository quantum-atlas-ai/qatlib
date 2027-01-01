/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Degree in the unknown set of unmarked items

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

/-- The product of the input bits in S, evaluated on the unmarked set T. -/
def monomial (S T : Finset I) : ℂ := if S ⊆ T then 1 else 0

/-- Functions of the hidden subset representable by polynomials of degree at most d. -/
def level (I : Type) [DecidableEq I] (d : ℕ) : Submodule ℂ (Finset I → ℂ) :=
  Submodule.span ℂ {u | ∃ S : Finset I, S.card ≤ d ∧ monomial S = u}

/-- Every product of at most d input bits lies in the indicated subspace. -/
theorem basis (S : Finset I) (h : S.card ≤ n) : monomial S ∈ level I n :=
  Submodule.subset_span ⟨S,h,rfl⟩

/-- Increasing the degree allowance cannot remove a function. -/
theorem promote (h : n ≤ k) : level I n ≤ level I k := by
  apply Submodule.span_mono
  rintro _ ⟨S,hs,rfl⟩
  exact ⟨S,hs.trans h,rfl⟩

/-- A number independent of the unknown marking costs degree zero. -/
theorem constant (z : ℂ) (n : ℕ) : (fun _ => z) ∈ level I n := by
  have h : (fun _ : Finset I => z) = z • monomial (∅ : Finset I) := by
    funext t
    simp [monomial]
  rw [h]
  exact (level I n).smul_mem _ (basis _ (by simp))

/-- Monomial multiplication is set union because the variables are Boolean. -/
theorem times (A B : Finset I) : monomial A * monomial B = monomial (A ∪ B) := by
  funext T
  by_cases ha : A ⊆ T <;> by_cases hb : B ⊆ T <;>
    simp [monomial,Finset.union_subset_iff,ha,hb]

/-- Pointwise multiplication adds the degree bounds. -/
theorem product (hu : u ∈ level I n) (hv : v ∈ level I k) :
    u * v ∈ level I (n+k) := by
  unfold level at hu hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨a,ha,rfl⟩ := hu
    obtain ⟨b,hb,rfl⟩ := hv
    rw [times]
    exact basis _ ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
  | zero_left => simp
  | zero_right => simp
  | add_left u v w _ _ _ ih jh =>
    rw [add_mul]
    exact (level I _).add_mem ih jh
  | add_right u v w _ _ _ ih jh =>
    rw [mul_add]
    exact (level I _).add_mem ih jh
  | smul_left c u v _ _ ih =>
    rw [smul_mul_assoc]
    exact (level I _).smul_mem c ih
  | smul_right c u v _ _ ih =>
    rw [mul_smul_comm]
    exact (level I _).smul_mem c ih

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
