/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Elimination

@[expose] public section

/-!
# Table sizes and counted work of a contraction

The arithmetic model is that of the QITE dense solver. A table is
materialized once and shared by all its consumers. The alphabet and
the number of variables crossing a cut are separate parameters.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset
open Resource.DenseElimination

variable {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]

variable {K : Cuts N} {g : Factors D} {B w c : ℕ}

/-- Upper bound on the number of real arithmetic operations of one
contraction. The factor B^(w+1) counts a table key and one new label. -/
def work (N B w c : ℕ) : ℕ := N * (B ^ w * (B * (c+8)))

/-- A cut of width at most w needs at most B^w stored scalar entries. -/
theorem key_card (hB : 1 ≤ B) (hd : ∀ i, Fintype.card (D i) ≤ B)
    {A : Finset (Fin N)} (ha : A.card ≤ w) :
    Fintype.card (Key D A) ≤ B ^ w := by
  unfold Key
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : A, B := prod_le_prod fun j _ => hd j
    _ = B ^ A.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right hB ha

/-- A single transition enumerates at most B labels. Indexing into
the existing table and the fixed local data is free. -/
theorem transition_work (hd : ∀ i, Fintype.card (D i) ≤ B)
    (hc : ∀ i x, (g i x).work ≤ c)
    (i : Fin N) (f : Key D (K.live i.val) → ℂ) (x : Assignment D) :
    (transition K g i f x).work ≤ B * (c+8) := by
  simp only [transition, tabulate, Run.bind, Nat.add_zero]
  refine (sum_le_sum fun _ _ => Nat.add_le_add_right (hc i _) 8).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hd i)

/-- Bound the work already performed at every intermediate cut,
including all summations and the arithmetic of the site factors. -/
theorem messages_work (hB : 1 ≤ B) (hd : ∀ i, Fintype.card (D i) ≤ B)
    (hw : ∀ t ≤ N, (K.live t).card ≤ w) (hc : ∀ i x, (g i x).work ≤ c)
    (z : Assignment D) (s : ℕ) (hs : s ≤ N) :
    (messages K g z s).work ≤ work s B w c := by
  induction s with
  | zero => simp [messages, work]
  | succ s ih =>
    have he : s < N := hs
    rw [messages, dite_eq_left he]
    change (messages K g z s).work +
      ∑ y : Key D (K.live (s+1)), (transition K g ⟨s,he⟩ (messages K g z s).value
        (extend z (K.live (s+1)) y)).work ≤ _
    rw [work, Nat.succ_mul]
    refine Nat.add_le_add (ih (Nat.le_of_lt he)) ?_
    refine (sum_le_sum fun y _ => transition_work hd hc _ _ _).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (key_card hB hd (hw _ hs))

/-- One tabulated computation attains the full contraction with a
work bound linear in the number of sites at fixed alphabet and width. -/
theorem contract_spec (hg : Local K g) (hB : 1 ≤ B)
    (hd : ∀ i, Fintype.card (D i) ≤ B) (hw : ∀ t ≤ N, (K.live t).card ≤ w)
    (hc : ∀ i x, (g i x).work ≤ c) (z : Assignment D) :
    (contract K g z).value = partition g ∧ (contract K g z).work ≤ work N B w c :=
  ⟨contract_value hg z, messages_work hB hd hw hc z N le_rfl⟩

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
