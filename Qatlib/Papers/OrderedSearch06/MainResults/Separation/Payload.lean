/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Distribution

@[expose] public section

/-!
# Concatenating verified positive measures before reading their coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

/-- Existence of a positive measure with an exact mass and packet sum.
Carrying these two integers makes the verification of disjoint batches independent. -/
def Encoded (B D n w p : ℕ) : Prop :=
  ∃ r, valid D r ∧ mass r = w ∧ total B D n r = p

/-- Empty measure, used when there is no free skew component. -/
theorem empty (B D n : ℕ) : Encoded B D n 0 0 := ⟨[],rfl,rfl,rfl⟩

/-- Encode a packet in little-endian blocks of 384 bits each. -/
def chunks : List ℕ → ℕ
  | [] => 0
  | d::ds => d + 2^384 * chunks ds

/-- Adding measures adds their masses and packets. The no-carry bound
will be checked on the final mass alone. -/
theorem Encoded.add {B D n w p w' p' : ℕ} (h : Encoded B D n w p)
    (h' : Encoded B D n w' p') : Encoded B D n (w+w') (p+p') := by
  obtain ⟨r,hv,rfl,rfl⟩ := h
  obtain ⟨s,hs,rfl,rfl⟩ := h'
  refine ⟨r++s,?_⟩
  induction r with
  | nil => simp [hs,total,mass]
  | cons a r ih =>
    rcases a with ⟨x,u⟩
    simp only [valid,Bool.and_eq_true] at hv
    obtain ⟨ht,hw,hp⟩ := ih hv.2
    simp only [List.cons_append,valid,hv.1,ht,mass,total,hw,hp,Nat.add_assoc]
    exact ⟨rfl,trivial,trivial⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
