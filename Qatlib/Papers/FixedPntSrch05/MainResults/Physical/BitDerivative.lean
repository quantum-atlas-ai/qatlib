/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BitDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite differences lower degree on the Boolean cube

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

/-- Switch a single input bit on and off, independently of its old value. -/
def delta (i : I) (u : Finset I → ℂ) (T : Finset I) := u (insert i T) - u (T.erase i)

/-- A difference removes the tested variable from a monomial containing it. -/
theorem hit {S : Finset I} {i : I} (hi : i ∈ S) :
    delta i (monomial S) = monomial (S.erase i) := by
  funext T
  simp [delta,monomial,Finset.subset_insert_iff,Finset.subset_erase,hi]

/-- If the variable is absent the difference vanishes. -/
theorem absent {S : Finset I} {i : I} (hi : i ∉ S) :
    delta i (monomial S) = 0 := by
  funext T
  simp [delta,monomial,Finset.subset_insert_iff,Finset.subset_erase,hi]

/-- Taking a difference lowers the allowed degree by one. -/
theorem lower (i : I) (hu : u ∈ level I (n+1)) : delta i u ∈ level I n := by
  unfold level at hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨S,hS,rfl⟩ := hw
    by_cases hi : i ∈ S
    · rw [hit hi]
      exact basis _ (by rw [Finset.card_erase_of_mem hi]; omega)
    · rw [absent hi]
      exact (level _ _).zero_mem
  | zero =>
    rw [show delta i (0 : Finset I → ℂ) = 0 by funext T; simp [delta]]
    exact (level _ _).zero_mem
  | add x y _ _ ih jh =>
    rw [show delta i (x+y) = delta i x + delta i y by
      funext T; simp only [delta,Pi.add_apply]; ring]
    exact (level _ _).add_mem ih jh
  | smul c x _ ih =>
    rw [show delta i (c • x) = c • delta i x by funext T; simp [delta,mul_sub]]
    exact (level _ _).smul_mem c ih

/-- A degree-zero function is independent of the input. -/
theorem trivial_level (hu : u ∈ level I 0) (S : Finset I) : u S = u ∅ := by
  unfold level at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T,hT,rfl⟩ := hx
    simp [monomial,Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)]
  | zero => rfl
  | add x y _ _ ih jh => simp only [Pi.add_apply,ih,jh]
  | smul c x _ ih => simp only [Pi.smul_apply,ih]

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
