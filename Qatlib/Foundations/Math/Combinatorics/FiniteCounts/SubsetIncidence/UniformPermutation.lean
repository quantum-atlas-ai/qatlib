/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Point images under uniform permutations

A fixed point hits a given finite set under a uniformly sampled permutation
with probability equal to the fraction of labels in that set. Splitting off
one coordinate gives the corresponding marginal of a product of independent
uniform permutations.
-/

@[expose] public section

namespace Qatlib.Foundations.FiniteCounts.SubsetIncidence

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev Fiber (a x : V) := {e : Equiv.Perm V // e a = x}

private def swapFiber (a x y : V) : Fiber a x ≃ Fiber a y where
  toFun e := ⟨e.val.trans (Equiv.swap x y), by simp [e.property]⟩
  invFun e := ⟨e.val.trans (Equiv.swap x y), by simp [e.property]⟩
  left_inv e := by ext v; simp
  right_inv e := by ext v; simp

/-- The probability that a uniform random relabeling sends the chosen address into
the active subset is exactly the fraction of active labels in the universe. -/
theorem uniform_permutation_hit_fraction (a : V) (active : Finset V) :
    (Nat.card {e : Equiv.Perm V // e a ∈ active} : ℝ) / Nat.card (Equiv.Perm V) =
      (active.card : ℝ) / Fintype.card V := by
  classical
  let tagged : {e : Equiv.Perm V // e a ∈ active} ≃ Σ x : active, Fiber a x.val :=
    { toFun := fun e => ⟨⟨e.val a,e.property⟩,e.val,rfl⟩
      invFun := fun p => ⟨p.2.val, by rw [p.2.property]; exact p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨x,hx⟩,⟨e,he⟩⟩ => by change e a = x at he; subst x; rfl }
  have hh (x : V) : Nat.card (Fiber a x) = Nat.card (Fiber a a) := Nat.card_congr (swapFiber a x a)
  have count : Nat.card {e : Equiv.Perm V // e a ∈ active} = active.card * Nat.card (Fiber a a) := by
    rw [Nat.card_congr tagged,Nat.card_sigma]
    simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]
  have total : Nat.card (Equiv.Perm V) = Fintype.card V * Nat.card (Fiber a a) := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv (fun e : Equiv.Perm V => e a)).symm, Nat.card_sigma]
    change (∑ x : V, Nat.card (Fiber a x)) = _
    simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  have : Nonempty (Fiber a a) := ⟨⟨Equiv.refl V,rfl⟩⟩
  have hpos : Nat.card (Fiber a a) ≠ 0 := Nat.card_pos.ne'
  rw [count,total]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast hpos)

/-- A fixed coordinate of a product of independent uniform permutations has the
same mass on an arbitrary target subset as one uniform permutation. -/
theorem product_permutation_hit_fraction {I : Type} [Fintype I] [DecidableEq I]
    (i : I) (a : V) (active : Finset V) :
    (Nat.card {ω : I → Equiv.Perm V // ω i a ∈ active} : ℝ) / Nat.card (I → Equiv.Perm V) =
      (active.card : ℝ) / Fintype.card V := by
  classical
  let R := {j : I // j ≠ i} → Equiv.Perm V
  let e := Equiv.funSplitAt i (Equiv.Perm V)
  let f : {ω : I → Equiv.Perm V // ω i a ∈ active} ≃
      {π : Equiv.Perm V // π a ∈ active} × R :=
    (e.subtypeEquiv (q := fun (p : Equiv.Perm V × R) => p.1 a ∈ active)
      (fun _ => Iff.rfl)).trans (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun π : Equiv.Perm V => π a ∈ active))
  rw [Nat.card_congr f,Nat.card_congr e,Nat.card_prod,Nat.card_prod]
  have hne : (Nat.card R : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  push_cast
  rw [mul_div_mul_right _ _ hne]
  exact uniform_permutation_hit_fraction a active

end Qatlib.Foundations.FiniteCounts.SubsetIncidence
