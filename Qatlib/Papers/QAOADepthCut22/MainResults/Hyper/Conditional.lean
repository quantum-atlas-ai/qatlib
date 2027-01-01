/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Exchange
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Contracting several factors in the same layer

A fresh block of variables appears in only one factor. The factor
can therefore be replaced by its conditional weighted sum. For
the joint replacement, each uncontracted and contracted factor
must be independent of the other blocks.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions

variable {V : Type} [DecidableEq V] [Fintype V] {p k : ℕ} (β : Fin p → ℝ)

/-- A factor does not inspect any member of S. -/
def outside (S : Finset V) (F : (V → Bits p) → ℂ) : Prop :=
  ∀ z w, (∀ v, v ∉ S → w v = z v) → F w = F z

/-- Replace a local factor in a larger product by its conditional sum. -/
theorem integrate_one {S : Finset V} (e : Fin k ≃ S)
    {A F G : (V → Bits p) → ℂ} (ha : outside S A)
    (h : ∀ z, ∑ b : Paths p k, (∏ i, f β (b i)) * F (put e z b) = G z) :
    integral β (fun z => A z * F z) = integral β (fun z => A z * G z) := by
  rw [← resample e β]
  congr 1
  funext z
  rw [← h z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [ha z _ (fun _ hv => put_out e hv z b),mul_left_comm]

variable {E : Type} [DecidableEq E] {S : E → Finset V}

/-- Simultaneous conditional sums over the blocks indexed by R. -/
theorem integrate_layer (R : Finset E)
    {A : (V → Bits p) → ℂ} {F G : E → (V → Bits p) → ℂ}
    (ha : ∀ i ∈ R, outside (S i) A)
    (hf : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → outside (S i) (F j))
    (hg : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → outside (S i) (G j))
    (h : ∀ i ∈ R, ∃ e : Fin k ≃ S i,
      ∀ z, ∑ b : Paths p k, (∏ u, f β (b u)) * F i (put e z b) = G i z) :
    integral β (fun z => A z * ∏ i ∈ R, F i z) =
      integral β (fun z => A z * ∏ i ∈ R, G i z) := by
  induction R using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i R hi ih =>
    have hx := Finset.mem_insert_self i R
    have hx' (j) (hj : j ∈ R) : j ∈ insert i R := Finset.mem_insert_of_mem hj
    have hA : outside (S i) (fun z => A z * ∏ j ∈ R, F j z) := by
      intro z w hw
      refine congrArg₂ (· * ·) (ha i hx z w hw) ?_
      exact Finset.prod_congr rfl fun j hj =>
        hf i hx j (hx' j hj) (fun h' => hi (h' ▸ hj)) z w hw
    obtain ⟨e,he⟩ := h i hx
    have h₁ := integrate_one β e hA he
    have h₂ := ih (A := fun z => A z * G i z)
      (fun j hj z w hw => congrArg₂ (· * ·) (ha j (hx' j hj) z w hw)
        (hg j (hx' j hj) i hx (fun h' => hi (h' ▸ hj)) z w hw))
      (fun j hj l hl => hf j (hx' j hj) l (hx' l hl))
      (fun j hj l hl => hg j (hx' j hj) l (hx' l hl))
      (fun j hj => h j (hx' j hj))
    simp only [Finset.prod_insert hi]
    simp only [mul_assoc] at h₂
    simp only [mul_assoc] at h₁
    simp_rw [mul_comm (∏ j ∈ R, F j _) _] at h₁
    exact h₁.trans h₂

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
