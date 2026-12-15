/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.Th4Expander.Basic

/-!
# Graph-local steps for the regular-graph detector

On an undirected regular graph, the corrected walk in [Szegedy2004] can be executed on directed
edges. Its row reflection mixes only edges with the same tail. Its register swap reverses an
edge, moving the tail to a neighbor. This identifies the locality of the walk dynamics used
in the Theorem 4 search bound.

## References

* [Szegedy, 2004][Szegedy2004]
-/

@[expose] public section
noncomputable section

open Matrix
open Qatlib.Concepts.WalkSearch.Th4Expander
open Qatlib.Concepts.WalkSearch.Th4Expander.Basic
open Qatlib.Concepts.WalkSearch.Detection
open Qatlib.Concepts.WalkSearch.ProjectorCS
open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open scoped BigOperators

namespace Qatlib.Papers.QWalkSpectra04.Th4Expander

/-- Vectors supported on ordered pairs forming directed edges of the graph. -/
def OnEdges {n : ℕ} (adj : Fin n → Fin n → Bool) (v : Fin n × Fin n → ℂ) : Prop :=
  ∀ p, adj p.1 p.2 = false → v p = 0

/-- Reflection about the row frame of the unmarked vertices. -/
def expanderRowReflection {n : ℕ} (d : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Finset (Fin n)) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  let F := unmarkedRowFrame (expanderStep n d adj) S
  ReflectionAbout (F * Fᴴ)

/-- Every off-diagonal transition of the corrected row reflection mixes two directed edges
with the same tail. -/
theorem expanderRowReflection_transition {n : ℕ} (d : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Finset (Fin n)) {p q : Fin n × Fin n} (hne : p ≠ q)
    (hamp : expanderRowReflection d adj S p q ≠ 0) :
    p.1 = q.1 ∧ adj p.1 p.2 = true ∧ adj q.1 q.2 = true := by
  let F := unmarkedRowFrame (expanderStep n d adj) S
  have hz (r : Fin n × Fin n) (x : Unmarked (Fin n) S)
      (hr : r.1 ≠ x.val ∨ adj r.1 r.2 = false) : F r x = 0 := by
    rcases hr with h | h
    · simp [F, unmarkedRowFrame, SzegedyIsometry, h]
    · by_cases he : r.1 = x.val
      · rw [he] at h
        simp [F, unmarkedRowFrame, SzegedyIsometry, expanderStep, he, h]
      · simp [F, unmarkedRowFrame, SzegedyIsometry, he]
  have hproject (hzero : ∀ x : Unmarked (Fin n) S, F p x = 0 ∨ F q x = 0) :
      (F * Fᴴ) p q = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    rcases hzero x with hp | hq
    · rw [hp, zero_mul]
    · rw [Matrix.conjTranspose_apply, hq, star_zero, mul_zero]
  have hentry : (F * Fᴴ) p q ≠ 0 := by
    intro h
    apply hamp
    change ReflectionAbout (F * Fᴴ) p q = 0
    simp [ReflectionAbout, Matrix.one_apply_ne hne, h]
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact hentry (hproject fun x => by
      by_cases hx : p.1 = x.val
      · exact Or.inr (hz q x (.inl fun hq => h (hx.trans hq.symm)))
      · exact Or.inl (hz p x (.inl hx)))
  · cases hp : adj p.1 p.2
    · exact False.elim (hentry (hproject fun x => .inl (hz p x (.inr hp))))
    · rfl
  · cases hq : adj q.1 q.2
    · exact False.elim (hentry (hproject fun x => .inr (hz q x (.inr hq))))
    · rfl

/-- Row reflection preserves directed-edge support. -/
theorem expanderRowReflection_onEdges {n : ℕ} (d : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Finset (Fin n)) {v : Fin n × Fin n → ℂ} (hv : OnEdges adj v) :
    OnEdges adj (expanderRowReflection d adj S *ᵥ v) := by
  intro p hp
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro q _
  by_cases h : p = q
  · subst q
    rw [hv p hp, mul_zero]
  · have hq : expanderRowReflection d adj S p q = 0 := by
      by_contra hq
      have hed := (expanderRowReflection_transition d adj S h hq).2.1
      rw [hp] at hed
      contradiction
    rw [hq, zero_mul]

/-- Reversing each directed edge preserves edge support by graph symmetry. -/
theorem expanderSwap_onEdges {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) {v : Fin n × Fin n → ℂ} (hv : OnEdges adj v) :
    OnEdges adj (SwapGate *ᵥ v) := by
  rw [applyGate_swapGate]
  intro p hp
  exact hv p.swap (by simpa only [Prod.fst_swap, Prod.snd_swap, ← hsym p.1 p.2] using hp)

/-- The prepared starting state has no support outside directed edges. -/
theorem expanderInitial_onEdges {n : ℕ} (d : ℕ) (adj : Fin n → Fin n → Bool) :
    OnEdges adj (detectionInitial (expanderStep n d adj)) := by
  intro p hp
  rw [detectionInitial, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : p.1 = x
  · rw [hx] at hp
    simp [SzegedyIsometry, expanderStep, hx, hp]
  · simp [SzegedyIsometry, hx]

/-- The actual corrected walk alternates local mixing of outgoing edges and edge reversal.
For every power, the state stays on directed edges. -/
theorem expanderWalk_pow_onEdges {n : ℕ} (d : ℕ) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (S : Finset (Fin n))
    (K : ℕ) {v : Fin n × Fin n → ℂ} (hv : OnEdges adj v) :
    OnEdges adj (correctedMarkedWalk (expanderStep n d adj) S ^ K *ᵥ v) := by
  induction K with
  | zero => simpa only [pow_zero, Matrix.one_mulVec] using hv
  | succ K ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      let R := expanderRowReflection d adj S
      change OnEdges adj ((SwapGate * R * SwapGate * R) *ᵥ _)
      simp only [← Matrix.mulVec_mulVec]
      exact expanderSwap_onEdges adj hsym (expanderRowReflection_onEdges d adj S
        (expanderSwap_onEdges adj hsym (expanderRowReflection_onEdges d adj S ih)))

/-- The corrected expander detector admits a row-preparation unitary and has constant average
success within the Theorem 4 horizon. Every walk iterate of the actual initial state is
supported on directed edges. -/
theorem correctedExpanderDetection_local {n d : ℕ} (adj : Fin n → Fin n → Bool)
    (f : Fin n → Bool) (δ : ℝ) (j : Fin n) (hn : 0 < n)
    (hsym : ∀ i j, adj i j = adj j i) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hgap : SymmetricChainGap (expanderStep n d adj) δ) (hmarked : ∃ i, f i = true) :
    let S := Finset.univ.filter (fun i => f i = true)
    let P := expanderStep n d adj
    let L := expanderSearchLength n δ
    ∃ U : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n × Fin n) ℂ ∧
      (∀ i, U *ᵥ TensorState (Ket i) (Ket j) = SzegedyIsometry P *ᵥ Ket i) ∧
      (1 / 32 : ℝ) ≤ (∑ k : Fin L, detectionProbability U S j (k.val + 1)) / (L : ℝ) ∧
      (L : ℝ) ≤ 1000 * Real.sqrt ((n : ℝ) / δ) + 1 ∧
      ∀ K, OnEdges adj (correctedMarkedWalk P S ^ K *ᵥ detectionInitial P) := by
  obtain ⟨U, hU, hprep⟩ := source_theorem_four_walk_oracle (Fin n) (expanderStep n d adj) j hgap.1
  obtain ⟨hs, _, hcost⟩ := source_theorem_four_grover n d adj f δ j U hn hδ hδ1 hgap hmarked hU hprep
  exact ⟨U, hU, hprep, hs, hcost, fun K => expanderWalk_pow_onEdges d adj hsym _ K
    (expanderInitial_onEdges d adj)⟩

end Qatlib.Papers.QWalkSpectra04.Th4Expander
