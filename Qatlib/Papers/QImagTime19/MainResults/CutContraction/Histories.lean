/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Frontier

@[expose] public section

/-!
# Finite local histories on a Trotter path

A wire is constant whenever a filter in Eq. (23) of
arXiv:1901.07653v3 does not act on it. The labels can be indexed
by the initial bit and one new bit per visit, without enumerating
a bit at every global time.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset

variable {N L : ℕ} {S : Fin L → Finset (Fin N)}

/-- One wire history respecting every inactive time step. -/
abbrev History (S : Fin L → Finset (Fin N)) (i : Fin N) :=
  {x : Fin (L+1) → Bool // ∀ j : Fin L, i ∉ S j → x j.succ = x j.castSucc}

/-- A short record containing only the initial bit and the active transitions. -/
abbrev Code (S : Fin L → Finset (Fin N)) (i : Fin N) := Bool × (touches S i → Bool)

/-- Extract the short record of a wire history. -/
def encode {i : Fin N} (x : History S i) : Code S i :=
  (x.val 0, fun j => x.val j.val.succ)

/-- Read the bit at an arbitrary time from the compressed label, copying
the previous value at each step that misses the site. -/
def atTime {i : Fin N} (b : Code S i) : Fin (L+1) → Bool :=
  Fin.induction b.1 fun j prev =>
    if h : i ∈ S j then b.2 ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩ else prev

/-- The decoding operation constructs only admissible histories. -/
def decode {i : Fin N} (b : Code S i) : History S i :=
  ⟨atTime b, fun j h => by simp [atTime, Fin.induction_succ, h]⟩

/-- An explicit bijection allows each label to be generated from exactly
one independent bit at time zero and one per visit. -/
def historyEquiv (S : Fin L → Finset (Fin N)) (i : Fin N) : History S i ≃ Code S i where
  toFun := encode
  invFun := decode
  left_inv := by
    intro x
    apply Subtype.ext
    funext j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      change atTime (encode x) j.succ = x.val j.succ
      change atTime (encode x) j.castSucc = x.val j.castSucc at ih
      by_cases h : i ∈ S j
      · simp [atTime, Fin.induction_succ, h, encode]
      simp only [atTime, Fin.induction_succ, h, ↓reduceDIte] at ih ⊢
      exact ih.trans (x.property j h).symm
  right_inv := by
    intro b
    refine Prod.ext rfl ?_
    funext j
    have h := (mem_filter.mp j.property).2
    simp [encode, decode, atTime, Fin.induction_succ, h]

/-- Independent bra and ket histories on one site. -/
abbrev PairHistory (S : Fin L → Finset (Fin N)) (i : Fin N) :=
  History S i × History S i

/-- Each wire with r visits has exactly 4^(r+1) bra-ket histories. -/
theorem pair_card (S : Fin L → Finset (Fin N)) (i : Fin N) :
    Fintype.card (PairHistory S i) = 4 ^ ((touches S i).card + 1) := by
  rw [Fintype.card_prod, Fintype.card_congr (historyEquiv S i)]
  simp only [Code, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_coe]
  rw [pow_succ, show 4 = 2*2 by rfl, mul_pow]
  ring

/-- A uniform bound on the paired alphabets from the physical site load. -/
theorem alphabet {r : ℕ} (hr : Load S r) (i : Fin N) :
    Fintype.card (PairHistory S i) ≤ 4 ^ (r+1) := by
  rw [pair_card]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hr i) 1)

/-- The idle all-zero pair is a valid filler for unused labels. -/
def blank (S : Fin L → Finset (Fin N)) : Assignment (PairHistory S) :=
  fun _ => (⟨fun _ => false, fun _ _ => rfl⟩, ⟨fun _ => false, fun _ _ => rfl⟩)

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
