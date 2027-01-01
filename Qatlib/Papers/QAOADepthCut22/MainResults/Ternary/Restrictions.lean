/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Interaction
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Descent

@[expose] public section

/-!
# Restricting paths at a column and inserting spin observables

The cutoff is a diagonal projector on every pair at or beyond the
requested column. The sampled spins are recorded by multiplicative
weights.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message Chain

namespace Chain

/-- Multiply every local field by a supplied weight. -/
def localize (L : Chain) (w : ℕ → Site → ℂ) : Chain :=
  { L with single := fun i x => L.single i x * w i x }

theorem path_localize (L : Chain) (w : ℕ → Site → ℂ) {t : ℕ} (x : Fin (t+1) → Site) :
    (L.localize w).path t x = L.path t x * ∏ i : Fin t, w i (x i.castSucc) := by
  rw [path,path,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : (L.localize w).edge = L.edge := rfl
  simp only [he]
  simp only [localize]
  ring

/-- Multiply by the forward spin at index r. -/
def mark (L : Chain) (r : ℕ) := L.localize fun i x => if i = r then spin x.1 else 1

/-- Retain precisely the paths with all pairs aligned from s onward. -/
def align (L : Chain) (s : ℕ) :=
  L.localize fun i x => if s ≤ i ∧ x.1 ≠ x.2 then 0 else 1

variable {p : ℕ} (L : Chain) (a : Bits p)

theorem path_mark (r : Fin p) :
    (L.mark r).path p (word a) = L.path p (word a) * spin (a (left r)) := by
  rw [mark,path_localize]
  simp only [word_old,slice,← Fin.ext_iff,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

theorem path_align (s : ℕ) :
    (L.align s).path p (word a) = if T a ≤ s then L.path p (word a) else 0 := by
  rw [align,path_localize]
  by_cases h : T a ≤ s
  · rw [ite_eq_left h,Finset.prod_eq_one,mul_one]
    intro i _
    rw [word_old,slice]
    exact ite_eq_right fun ⟨ha,hb⟩ => hb ((level_le a s).mp h i ha)
  · rw [ite_eq_right h]
    rw [level_le] at h
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ _),mul_zero]
    rw [word_old,slice]
    exact ite_eq_left ⟨hi,he⟩

end Chain

namespace Input

variable {p : ℕ} {P : Input} {β γ : Fin p → ℝ}
  (h : P.agreesWith β γ (upper (G β γ p)))

private theorem weighted (a : Bits p) (hh : P.agreesWith β γ (upper (G β γ p))) :
    P.chain.path p (word a) * (1/2:ℂ) = weight β γ p a := by
  rw [path_eq hh]
  exact placedWeight_eq β γ (t := p) (fun _ _ _ _ => rfl) (depth_bound a)

include h in
/-- A marked and restricted chain gives a positive triangular matrix entry. -/
theorem triangular_sum {r s : Fin p} (hrs : r < s) :
    (((P.chain.mark r).mark s).align s).sum p (terminal fun _ => 1) =
      G β γ p (left r) (left s) := by
  rw [terminal_sum,G_restrict β γ p hrs (Or.inl rfl),Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [path_align,path_mark,path_mark,← weighted a h,zz_factor]
  split <;> ring

include h in
/-- The terminal spin plays the role of the second mark in the center row. -/
theorem central_sum (r : Fin p) :
    (P.chain.mark r).sum p (terminal spin) = G β γ p (middle p) (left r) := by
  rw [terminal_sum,G_moment,moment]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [path_mark,← weighted a h,zz_factor]
  ring

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
