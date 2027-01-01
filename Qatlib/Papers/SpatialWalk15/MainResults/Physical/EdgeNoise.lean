/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Multiplicities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Words in entries of the centered adjacency matrix

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Centered adjacency entry indexed by an unordered vertex pair.
A loop contributes identically zero. -/
def noise (p : unitInterval) (G : SimpleGraph V) (e : Sym2 V) :=
  if h : e ∈ Sym2.diagSetᶜ then fluctuation p (bits G ⟨e,h⟩) else 0

omit [Fintype V] in
/-- Off-diagonal entries use the true mean p. -/
theorem noise_entry (p : unitInterval) (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    noise p G s(i,j) = G.adjMatrix ℝ i j - if i = j then 0 else (p:ℝ) := by
  by_cases h : i = j
  · subst j
    simp [noise]
  have ho : s(i,j) ∈ (Sym2.diagSet : Set (Sym2 V))ᶜ := by simpa using h
  rw [noise,dite_eq_left ho,ite_eq_right h,adjMatrix_apply]
  by_cases he : G.Adj i j <;> simp [fluctuation,bits,he]

/-- The expectation estimate permits arbitrary index coincidences, loops
and reversals. Only the number of different unordered pairs enters it. -/
theorem noise_bound (f : ι → Sym2 V) (hz : 0 ≤ z) (hx : 1 ≤ x)
    (hp : (p:ℝ) ≤ z*x^2) :
    |mean p (fun G => ∏ i, noise p G (f i))| ≤
      z^(Finset.univ.image f).card * x^Fintype.card ι := by
  by_cases he : ∀ i, f i ∈ Sym2.diagSetᶜ
  · let g : ι → EdgeIndex V := fun i => ⟨f i,he i⟩
    have hc : (Finset.univ.image f).card = (Finset.univ.image g).card := by
      have hf : f = (Subtype.val : EdgeIndex V → Sym2 V) ∘ g := rfl
      rw [hf,← Finset.image_image,Finset.card_image_of_injective _ Subtype.val_injective]
    have ha : ∀ (G : SimpleGraph V) (i : ι),
        noise p G (f i) = fluctuation p (bits G (g i)) := by
      intro G i
      rw [noise,dite_eq_left (he i)]
    simp_rw [ha,hc]
    exact mean_word_le g hz hx hp
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hv : ∀ G : SimpleGraph V, (∏ j, noise p G (f j)) = 0 := by
    intro G
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [noise,dite_eq_right hi]
  simp_rw [hv]
  rw [mean_const,abs_zero]
  have hw := le_trans zero_le_one hx
  positivity

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
