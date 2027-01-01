/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Locality
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Multiplicative moments for disjoint Heisenberg supports

Combine the product-state identity of Section III with a finite
induction. The observable in each factor may be any real diagonal
readout of the same measured string.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Matrix Graph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V I : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : SimpleGraph V} [Fintype G.edgeSet] (β γ : Fin p → ℝ)

private theorem pull_one (C : (V → Bool) → ℝ) :
    pull (circuit p β γ C) (driver (fun _ => 1)) = 1 := by
  have he : driver (V := V) (fun _ => 1) = 1 := by
    ext x y
    by_cases hx : x = y <;> simp [driver,Matrix.one_apply,hx]
  rw [he,pull,Matrix.mul_one]
  exact (circuit_unitary β γ C).1

private theorem pull_times (C A B : (V → Bool) → ℝ) :
    pull (circuit p β γ C) (driver (fun x => A x * B x)) =
      pull (circuit p β γ C) (driver A) * pull (circuit p β γ C) (driver B) := by
  have he : driver (fun x => A x * B x) = driver A * driver B := by
    rw [driver,driver,driver,Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    exact Complex.ofReal_mul _ _
  have hu : circuit p β γ C * (circuit p β γ C)ᴴ = 1 := (circuit_unitary β γ C).2
  rw [he]
  simp only [pull,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (circuit p β γ C) (circuit p β γ C)ᴴ,hu,Matrix.one_mul]

/-- Joint moments on any number of disjoint supports. The equality
is under the actual common Born distribution of the original circuit. -/
theorem independent_product (f : I → (V → Bool) → ℝ) (S : I → Finset V)
    (hs : ∀ i, ActsOn (S i) (pull (circuit p β γ (cut G.edgeFinset)) (driver (f i))))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (s : Finset I) :
    ActsOn (s.biUnion S) (pull (circuit p β γ (cut G.edgeFinset))
      (driver (fun x => ∏ i ∈ s, f i x))) ∧
    (distribution β γ G).expect (fun x => ∏ i ∈ s, f i x) =
      ∏ i ∈ s, (distribution β γ G).expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,pull_one]
    refine ⟨fun _ _ => ⟨Commute.one_right _,Commute.one_right _⟩,?_⟩
    simp [FinDist.expect,FinDist.sum_one]
  | @insert i s hi ih =>
    have hdis : Disjoint (S i) (s.biUnion S) := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp hw
      exact Finset.disjoint_left.mp (hd i j (by rintro rfl; contradiction)) hv hm
    simp only [Finset.prod_insert hi,Finset.biUnion_insert,pull_times]
    refine ⟨((hs i).mono Finset.subset_union_left).mul (ih.1.mono Finset.subset_union_right),?_⟩
    rw [← ih.2]
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_mul,Graph.read,Graph.read,Graph.read,pull_times]
    exact vacuum_factor (hs i) ih.1 hdis

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
