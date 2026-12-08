/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AlgGeomCode25.MainResults.HermitianAffinePoints
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# List constraints and the Prange baseline

[GuJordan2025], §4, Eq. (9), predicts a density r/q² on the coordinates left
after satisfying an information set. For the dimension-one constant evaluation
code and identical allowed lists, satisfying one coordinate satisfies them all.
Independent uniformly sampled residual lists give the stated one-coordinate
density. Figure 1(a) also uses the real-valued half density at alphabet size 25.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AlgGeomCode25.MainResults

/-- The satisfaction objective in Eq. (7), counting the coordinates whose evaluation
belongs to its own list. -/
def listScore {I A : Type*} [Fintype I] [DecidableEq A] (allowed : I → Finset A) (word : I → A) : ℕ :=
  (Finset.univ.filter (fun i => word i ∈ allowed i)).card

/-- The degree-one evaluation space of the genus-one example has one independent
constant codeword. Any one-dimensional code containing the all-ones evaluations
therefore consists of constant evaluations. -/
theorem dimension_one_constants {I K : Type*} [Nonempty I] [Field K] (C : Submodule K (I → K))
    [FiniteDimensional K C] (hd : Module.finrank K C = 1) (hone : (fun _ : I => (1 : K)) ∈ C)
    (v : C) : ∃ a : K, (v : I → K) = fun _ => a := by
  let u : C := ⟨_,hone⟩
  have hne : u ≠ 0 := by
    intro h
    let i : I := Classical.choice ‹Nonempty I›
    have he := congrArg (fun w : C => w.val i) h
    exact one_ne_zero he
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' u hne).mp hd v
  refine ⟨a,?_⟩
  funext i
  have he := congrArg (fun w : C => w.val i) ha
  simpa [u] using he.symm

/-- On a constant codeword, a shared list containing its information-set symbol
is satisfied at every evaluation point. -/
theorem shared_list_score {I A : Type*} [Fintype I] [DecidableEq A]
    (F : Finset A) (a : A) (ha : a ∈ F) :
    listScore (fun _ : I => F) (fun _ => a) = Fintype.card I := by
  simp [listScore,ha]

/-- The exact number of affine points on the genus-one Hermitian curve over F₄. -/
theorem four_symbol_point_count :
    Nat.card {p : GaloisField 2 2 × GaloisField 2 2 // p.2 ^ 2 + p.2 = p.1 ^ 3} = 8 := by
  let := Fintype.ofFinite (GaloisField 2 2)
  have h := hermitian_affine_card (ZMod 2) (GaloisField 2 2) (GaloisField.finrank 2 (by decide))
  simpa [Nat.card_eq_fintype_card, ZMod.card] using h

local instance : DecidableEq (GaloisField 2 2) := Classical.decEq _

/-- At n=8, k=1 and r=2 over F₄, the baseline in Eq. (9) is 9/16. For the
identical lists {0,1} the interpolated constant satisfies eight constraints for
every choice of its information symbol. -/
theorem prange_shared_list_counterexample :
    let I := {p : GaloisField 2 2 × GaloisField 2 2 // p.2 ^ 2 + p.2 = p.1 ^ 3}
    let F : Finset (GaloisField 2 2) := {0,1}
    F.card = 2 ∧ (∀ a ∈ F, @listScore I (GaloisField 2 2) (Fintype.ofFinite I) _ (fun _ => F) (fun _ => a) = 8) ∧
      (1 + ((2 : ℝ)/4)*(8-1))/8 = 9/16 ∧ (9 : ℝ)/16 < 1 := by
  classical
  dsimp only
  refine ⟨by simp, ?_, by norm_num, by norm_num⟩
  intro a ha
  let := Fintype.ofFinite {p : GaloisField 2 2 × GaloisField 2 2 // p.2 ^ 2 + p.2 = p.1 ^ 3}
  rw [shared_list_score _ _ ha, ←Nat.card_eq_fintype_card]
  exact four_symbol_point_count

/-- A half-alphabet list exists only for even alphabet cardinality. In particular
the density 1/2 in Figure 1(a) cannot be attained by any list over 25 symbols. -/
theorem odd_alphabet_half_density {A : Type*} [Fintype A] (hodd : Odd (Fintype.card A))
    (F : Finset A) : 2 * F.card ≠ Fintype.card A := by
  obtain ⟨k,hk⟩ := hodd
  omega

end Qatlib.Papers.AlgGeomCode25.MainResults
