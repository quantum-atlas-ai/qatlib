/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Transfer
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Tuples
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Stability
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Deterministic transfer from a coupled path of sparse signed tuples

Coordinates can be repeated and no regularity is required of the input.
Every quantity in the hypotheses is a property of the classical tuples,
signs, graph sizes, or the chosen interpolation mesh.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Function Regular Sampling

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {k D p L : ℕ} {a b c θ : ℝ}
  {T : ℕ → E → Fin (k+1) → V} {J : ℕ → E → Bool}

/-- Total bound on overlap drift per edited tuple times the number
of original variables. Both graph modifications are included. -/
def load (k D p : ℕ) := 4 * trimFactor k D * cone k D p

/-- The raw tuple conditions give a track of bounded-degree graphs,
with the event and endpoint measured on the original sites. -/
theorem track
    (hs : ∀ i < L, ∃ C : Finset E, changes (T i) (T (i+1)) (J i) (J (i+1)) C ∧
      (load k D p : ℝ) * C.card ≤ (b-a) * Fintype.card V)
    (hg : ∀ i < L, gap (good (T 0) (J 0) θ) (good (T (i+1)) (J (i+1)) θ) a b)
    (he : ∀ x ∈ good (T 0) (J 0) θ, ∀ y ∈ good (T L) (J L) θ, overlap x y ≤ a)
    (hl : ∀ i ≤ L, (Fintype.card E + θ * Fintype.card V) / 2 +
      (discarded (T i) D).card ≤ c * Fintype.card E) :
    Track Embedding.inl (fun i => trim (T i) D) J (fun i => good (T i) (J i) θ)
      k D p L a b c where
  width i _ := trim_width (T i) D
  degree i _ := trim_degree (T i) D
  step := by
    intro i hi
    obtain ⟨C,hC,hc⟩ := hs i hi
    obtain ⟨G,hG,hg⟩ := stable D hC
    refine ⟨G,hG,le_trans ?_ hc⟩
    have h : 4 * G.card * cone k D p ≤ load k D p * C.card := by
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hg)).trans ?_
      exact le_of_eq (by unfold load;ring)
    exact_mod_cast h
  miss i hi := low (T i) (J i) D (hl i hi)
  gap := hg
  terminal := he

/-- A single path meeting the classical tests bounds the regular
tree value at every pair of angle lists of the given depth. -/
theorem threshold [Nonempty V] [Nonempty E] [NeZero k]
    (hD : 0 < D) (hab : a < b) (hb : b < 1) {δ : ℝ}
    (hs : ∀ i < L, ∃ C : Finset E, changes (T i) (T (i+1)) (J i) (J (i+1)) C ∧
      (load k D p : ℝ) * C.card ≤ (b-a) * Fintype.card V)
    (hg : ∀ i < L, gap (good (T 0) (J 0) θ) (good (T (i+1)) (J (i+1)) θ) a b)
    (he : ∀ x ∈ good (T 0) (J 0) θ, ∀ y ∈ good (T L) (J L) θ, overlap x y ≤ a)
    (hl : ∀ i ≤ L, (Fintype.card E + θ * Fintype.card V) / 2 +
      (discarded (T i) D).card ≤ c * Fintype.card E)
    (hδ : 0 < δ) (hc : c + 2*δ ≤ 1)
    (hf : ∀ i ≤ L, ((faults (trim (T i) D) p).card : ℝ) ≤ δ * Fintype.card E)
    (hsize : (↑(((k+1)*(D+1))^(p+p+1)) : ℝ) <
      (1 / (L+1:ℕ)) * δ^2 * Fintype.card E)
    (β γ : Fin p → ℝ) :
    target k D (finiteValue k β γ D).re < c + 2*δ :=
  (track hs hg he hl).transfer β γ hD hab hb hδ hc hf hsize

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
