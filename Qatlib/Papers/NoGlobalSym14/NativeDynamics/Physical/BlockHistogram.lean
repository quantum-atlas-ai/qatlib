/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.BlockLine
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinRigidity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identifying the outer label from one distinguished score

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A B : Type} {t : ℕ} {i j : Fin 3}
variable [Fintype B] {P Q : Board B}

/-- The exact histogram on an expanded line, with multiplicities given
by the two layer sizes of the outer square. -/
theorem histogram (P Q : Board B) (i : Fin 3) (a : High t) (b : B) (d : ℕ) :
    hist (expand t P Q) i (a,b) d =
    (2*t+1-a.val)*hist P i b d + a.val*hist Q i b d := by
  let p := fun z : Line (outer t) i a => total z.val.val = 2*t
  let f := fun z : Line (outer t) i a => hist (block P Q z.val.val) i b d
  rw [sum_blocks,← Fintype.sum_subtype_add_sum_subtype p f]
  have hp (z : {z // p z}) : f z.val = hist P i b d := by
    have h : total z.val.val.val = 2*t := z.property
    simp [f,block,h]
  have hq (z : {z // ¬p z}) : f z.val = hist Q i b d := by
    have h : total z.val.val.val ≠ 2*t := z.property
    simp [f,block,h]
  have h := layer_size i a
  rw [Nat.card_eq_fintype_card] at h
  simp only [hp,hq,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [show Fintype.card {z // p z} = 2*t+1-a.val from h,
    show Fintype.card {z // ¬p z} = a.val from upper_size i a]

/-- A score absent in P and present a fixed positive number of times
on every line of Q determines the high label. If the entire histogram
of Q is constant across lines, the rest identifies the line in P. -/
theorem expanded_separates (t : ℕ) (hs : Separates P) {d m : ℕ} (hm : 0 < m)
    (hp : ∀ i a, hist P i a d = 0) (hq : ∀ i a, hist Q i a d = m)
    (hu : ∀ i a j b, hist Q i a = hist Q j b) :
    Separates (expand t P Q) := by
  rintro i ⟨a,b⟩ j ⟨c,e⟩ h
  have ha : a = c := by
    have hh := congrFun h d
    simp only [histogram,hp,hq,mul_zero,zero_add] at hh
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm hh)
  subst c
  have he : hist P i b = hist P j e := by
    funext s
    have hh := congrFun h s
    rw [histogram,histogram,hu i b j e] at hh
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*t+1-a.val) (Nat.add_right_cancel hh)
  obtain ⟨hi,hb⟩ := hs i b j e he
  exact ⟨hi,Prod.ext rfl hb⟩

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
