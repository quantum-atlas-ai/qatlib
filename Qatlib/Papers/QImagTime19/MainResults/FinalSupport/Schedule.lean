/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SiteMove
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Untouched

@[expose] public section

/-!
# Use the given ordered term slots to prepare a terminal approximation

First set each single-qubit factor when a term containing its site is
visited. Combine the joint gate on B with the last scheduled operation.
This is a support-count result for Equation (38) of arXiv:1901.07653v3.
The one extra block B may be spatially disconnected. Intermediate
states are not required to reproduce the imaginary-time trajectory.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

variable {N m : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)} {B : Finset (Fin N)}
    {u a : Fin N → State Bool} {ψ₀ χ : State (Bits N)} {b : (B → Bool) → ℂ}

private def row (S : Fin m → Finset (Fin N)) (u a : Fin N → State Bool)
    (t : ℕ) (i : Fin N) : State Bool :=
  if ∃ j ∈ Finset.range t, i ∈ S (index m j) then a i else u i

private theorem first_row (S : Fin m → Finset (Fin N)) (u a : Fin N → State Bool) :
    row S u a 0 = u := by
  funext i
  simp [row]

private theorem last_row (ho : ∀ i, i ∉ active S → a i = u i) {L : ℕ} (h : m ≤ L) :
    row S u a L = a := by
  funext i
  unfold row
  split
  · rfl
  · rename_i hn
    apply (ho i _).symm
    intro hi
    obtain ⟨j,hj⟩ := mem_active.mp hi
    have he : index m j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    exact hn ⟨j.val,Finset.mem_range.mpr (j.isLt.trans_le h),he.symm ▸ hj⟩

private theorem next_row (S : Fin m → Finset (Fin N)) (u a : Fin N → State Bool) (t : ℕ) :
    ∀ i, i ∉ S (index m t) → row S u a (t+1) i = row S u a t i := by
  intro i hi
  simp [row,Finset.range_add_one,hi]

/-- In the original order every ordinary slot acts only on the term
sites. The final slot may additionally act on B. -/
def slot (S : Fin m → Finset (Fin N)) (B : Finset (Fin N)) (L t : ℕ) : Finset (Fin N) :=
  if t+1 = L then S (index m t) ∪ B else S (index m t)

/-- The prescribed terminal block-product state can be prepared on
these exact supports in any length containing at least one round. -/
theorem ordered {L : ℕ} (hL : m ≤ L) (hu : ∀ i, ‖u i‖ = 1)
    (hinit : ∀ x, amp ψ₀ x = ∏ i, amp (u i) (x i))
    (ha : ∀ i, ‖a i‖ = 1) (hout : ∀ i, i ∉ active S → a i = u i)
    (hχ : ‖χ‖ = 1)
    (hfinal : ∀ x, amp χ x = b (fun j : B => x j) * ∏ i ∈ Bᶜ, amp (a i) (x i)) :
    ∃ U : ℕ → Matrix (Bits N) (Bits N) ℂ,
      (∀ t, LocalUnitary (splitSites (slot S B L t)) (U t)) ∧ qiteSeq U ψ₀ L = χ := by
  have hrow (t : ℕ) (i : Fin N) : ‖row S u a t i‖ = 1 := by
    unfold row
    split <;> [exact ha i; exact hu i]
  choose W hw he using fun t => SiteMove.replace (hrow t) (hrow (t+1)) (next_row S u a t)
  obtain ⟨V,hV,hend⟩ := SiteMove.finish ha hχ hfinal
  let U (t : ℕ) := if t+1 = L then V * W t else W t
  refine ⟨U,?_,?_⟩
  · intro t
    let good (R : Finset (Fin N)) (A : Matrix (Bits N) (Bits N) ℂ) :=
      LocalUnitary (splitSites R) A
    change good (slot S B L t) (U t)
    by_cases h : t+1 = L
    · simp only [slot,U,h,↓reduceIte]
      exact SiteMove.merge (hw t) hV
    · simp only [slot,U,h,↓reduceIte]
      exact hw t
  have hpos := (Nat.pos_of_neZero m).trans_le hL
  have hp (t : ℕ) (ht : t ≤ L) :
      qiteSeq U ψ₀ t = if t = L then χ else tensor (row S u a t) := by
    induction t with
    | zero =>
      rw [qiteSeq,ite_eq_right (Ne.symm hpos.ne'),first_row]
      ext x
      exact hinit x
    | succ t ih =>
      rw [qiteSeq,ih (by omega),ite_eq_right (show t ≠ L by omega)]
      by_cases e : t+1 = L
      · rw [ite_eq_left e,show U t = V * W t from ite_eq_left e,
          act_mul,he,e,last_row hout hL,hend]
      · rw [ite_eq_right e,show U t = W t from ite_eq_right e,he]
  simpa using hp L le_rfl

/-- A single sequence of n times m actual local gates with explicit
physical supports and a width budget of |B|+k. -/
theorem schedule {n k : ℕ} (hn : 0 < n) (hk : ∀ j, (S j).card ≤ k)
    (hu : ∀ i, ‖u i‖ = 1) (hinit : ∀ x, amp ψ₀ x = ∏ i, amp (u i) (x i))
    (ha : ∀ i, ‖a i‖ = 1) (hout : ∀ i, i ∉ active S → a i = u i)
    (hχ : ‖χ‖ = 1)
    (hfinal : ∀ x, amp χ x = b (fun j : B => x j) * ∏ i ∈ Bᶜ, amp (a i) (x i)) :
    ∃ (T : ℕ → Finset (Fin N)) (U : ℕ → Matrix (Bits N) (Bits N) ℂ),
      (∀ t < n*m, LocalUnitary (splitSites (T t)) (U t) ∧
        U t ∈ Matrix.unitaryGroup (Bits N) ℂ ∧ (T t).card ≤ min N (B.card + k)) ∧
      qiteSeq U ψ₀ (n*m) = χ := by
  obtain ⟨U,hl,he⟩ := ordered (Nat.le_mul_of_pos_left m hn) hu hinit ha hout hχ hfinal
  refine ⟨slot S B (n*m),U,?_,he⟩
  intro t _
  refine ⟨hl t,SiteMove.global (hl t),le_min ?_ ?_⟩
  · simpa using Finset.card_le_univ (slot S B (n*m) t)
  · have h := hk (index m t)
    unfold slot
    split
    · exact (Finset.card_union_le _ _).trans (by omega)
    · omega

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
