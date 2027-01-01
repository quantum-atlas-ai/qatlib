/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.ProductEncoding

@[expose] public section

/-!
# One block of bits for each repetition

Use one marker bit and one bit per exceptional qubit for each of t
positions. Only one position is occupied in any basis component. This
requires t (b + 1) sites for b logical qubits, even for a full-rank
marginal. The marker distinguishes different positions when every
data bit is zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

namespace Encoding

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G] {t : ℕ}
  (f : Option I × Fin t ↪ G)

/-- The marker is always set in the occupied block. -/
def bit (x : I → Bool) : Option I → Bool
  | none => true
  | some i => x i

/-- Store exactly one label in one position. -/
def pattern (j : (I → Bool) × Fin t) (i : G) : Bool :=
  decide (∃ k, f (k,j.2) = i ∧ bit j.1 k = true)

theorem at_position (j : (I → Bool) × Fin t) (k : Option I) (l : Fin t) :
    pattern f j (f (k,l)) = if j.2 = l then bit j.1 k else false := by
  simp only [pattern,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases he : j.2 = l <;> simp [he]

omit [DecidableEq I] in
theorem off_layout (j : (I → Bool) × Fin t) {i : G} (hi : i ∉ Set.range f) :
    pattern f j i = false := by
  simp only [pattern,decide_eq_false_iff_not]
  exact fun ⟨k,h,_⟩ => hi ⟨(k,j.2),h⟩

theorem distinct : Function.Injective (pattern f) := by
  intro j k he
  have h := congrFun he (f (none,k.2))
  simp only [at_position,bit,ite_true] at h
  have hs : j.2 = k.2 := by simpa using h
  apply Prod.ext _ hs
  funext i
  have hh := congrFun he (f (some i,k.2))
  simpa only [at_position,hs,ite_true,bit] using hh

/-- The physical strings for all labels, with the marker preventing collisions. -/
def layout : (I → Bool) × Fin t ↪ (G → Bool) := ⟨pattern f,distinct f⟩

/-- At a fixed site and for a fixed logical label, at most one of the
repetitions puts the qubit outside its preferred direction. -/
theorem unique_position (x : I → Bool) (i : G) {k l : Fin t}
    (hk : layout f (x,k) i = true) (hl : layout f (x,l) i = true) : k = l := by
  change pattern f (x,k) i = true at hk
  change pattern f (x,l) i = true at hl
  simp only [pattern,decide_eq_true_eq] at hk hl
  obtain ⟨a,ha,_⟩ := hk
  obtain ⟨b,hb,_⟩ := hl
  exact congrArg Prod.snd (f.injective (ha.trans hb.symm))

end Encoding

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
