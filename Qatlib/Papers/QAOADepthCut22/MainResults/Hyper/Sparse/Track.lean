/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Link
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Tail
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# From classical geometry to a loss of circuit probability

A path simultaneously meets the overlap conditions on a distinguished
subset of the sites. Its graph need only have bounded degree. The
success sets are completely classical.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular

variable {X V E : Type} [Fintype X] [DecidableEq X] [DecidableEq V]
  [Fintype E] [DecidableEq E] {k D p L : ℕ} {a b c : ℝ}
  {H : ℕ → E → Finset V} {J : ℕ → E → Bool} {A : ℕ → Finset (X → Bool)}

/-- A finite classical interpolation between a reference problem and
a separated endpoint. Success is tested on the original site labels. -/
structure Track (ι : X ↪ V) (H : ℕ → E → Finset V) (J : ℕ → E → Bool)
    (A : ℕ → Finset (X → Bool)) (k D p L : ℕ) (a b c : ℝ) : Prop where
  /-- Every processed clause comprises k+1 distinct sites. -/
  width : ∀ i ≤ L, uniform (H i) k
  /-- A degree cap suffices on every processed graph. -/
  degree : ∀ i ≤ L, capped (H i) D
  /-- Edits are measured relative to the original overlap register. -/
  step : ∀ i < L, ∃ C : Finset E, edited (H i) (H (i+1)) (J i) (J (i+1)) C ∧
    4 * (C.card : ℝ) * (cone k D p : ℝ) ≤ (b-a) * Fintype.card X
  /-- Only classical low scores may miss the designated event. -/
  miss : ∀ i ≤ L, ∀ x, x ∘ ι ∉ A i → score (H i) (J i) x ≤ c * Fintype.card E
  /-- Coupled overlap exclusion between the anchor and each grid point. -/
  gap : ∀ i < L, Regular.gap (A 0) (A (i+1)) a b
  /-- All successful endpoint pairs have small overlap. -/
  terminal : ∀ x ∈ A 0, ∀ y ∈ A L, overlap x y ≤ a

namespace Track

variable [Nonempty X] {ι : X ↪ V} (P : Track ι H J A k D p L a b c)
  (β γ : Fin p → ℝ)
include P

/-- Start with exactly the same assignment at the anchor. A unit of
probability must be lost across the grid, by the endpoint exclusion. -/
theorem loss {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (K : Kit V E W F k D p) (hab : a < b) (hb : b < 1) :
    1 ≤ ∑ i ∈ Finset.range (L+1), ∑ y ∈ (A i)ᶜ, K.output (H i) (J i) β γ ι y := by
  let Q i := K.output (H i) (J i) β γ ι
  let R i := ∑ y ∈ linked (A 0) (A i) b, Q i y
  let Z i := ∑ y ∈ (A i)ᶜ, Q i y
  have h₀ : R 0 + Z 0 = 1 := by
    unfold R Z
    rw [linked_start _ hb,Finset.sum_add_sum_compl]
    exact K.output_total _ _ _ _ _
  have hL : R L = 0 := by
    unfold R
    rw [linked_end _ _ hab.le P.terminal,Finset.sum_empty]
  have hnext (i) (hi : i < L) : R i ≤ R (i+1) + Z (i+1) := by
    obtain ⟨C,he,hc⟩ := P.step i hi
    exact K.link (H i) (J i) β γ ι (H (i+1)) (J (i+1)) (P.width i hi.le)
      (P.degree i hi.le) (P.width _ hi) (P.degree _ hi) he hc (A 0) (A i) (A (i+1)) (P.gap i hi)
  have hp (j : ℕ) (hj : j ≤ L) : 1 ≤ R j + ∑ i ∈ Finset.range (j+1), Z i := by
    induction j with
    | zero => simpa using h₀.ge
    | succ j ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih (by omega),hnext j hj]
  have h := hp L le_rfl
  rw [hL,zero_add] at h
  exact h

end Track

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
