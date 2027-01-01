/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Projection
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Overlap
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transporting the original high-score event

All overlap and edit estimates are normalized by the number of actual
problem sites. None of the extra measurement bits counts towards it.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

/-- Bound on one affected cone, including the growth of edited labels. -/
def cone (k D p : ℕ) := factor k D ^ p * (((k+1)*(D+1))^p * (k+1))

open Circuit Regular

namespace Kit

variable {V E W F : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] {k D p : ℕ}
variable (K : Kit V E W F k D p) (H : E → Finset V) (J : E → Bool)
variable (β γ : Fin p → ℝ)
variable {X : Type} [Fintype X] [DecidableEq X] (ι : X ↪ V)
variable (A : E → Finset V) (B : E → Bool) {C : Finset E}
variable (hu : uniform H k) (hd : capped H D) (ha : uniform A k) (hb : capped A D)

include hu hd ha hb

omit [Fintype W] [DecidableEq X] in
/-- A changed original label can affect either the old or the new
cone. This counts only sites from the original overlap space. -/
theorem budget {G : Finset F} (hg : G.card ≤ C.card * factor k D ^ p) :
    2 * (K.exposed ι (affected (K.graph H) (K.graph A) p G)).card ≤
      4 * C.card * cone k D p := by
  have hs := (K.exposed_card ι _).trans (Sparse.affected_card
    (K.width H hu) (K.degree H hd) (K.width A ha) (K.degree A hb) p G)
  refine (Nat.mul_le_mul_left 2 hs).trans ?_
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right _ hg))).trans ?_
  unfold cone
  exact le_of_eq (by ring)

/-- A single bounded edit transmits the measured event through
the classical overlap gap on the original variables. -/
theorem link [Nonempty X] (h : edited H A J B C) {a b : ℝ}
    (hs : 4 * (C.card : ℝ) * (cone k D p : ℝ) ≤ (b-a) * Fintype.card X)
    (S U T : Finset (X → Bool)) (hg : gap S T a b) :
    ∑ y ∈ linked S U b, K.output H J β γ ι y ≤
      (∑ y ∈ linked S T b, K.output A B β γ ι y) +
      ∑ y ∈ Tᶜ, K.output A B β γ ι y := by
  obtain ⟨G,hG,he⟩ := K.bound H A J B C hu ha h
  let Z := K.exposed ι (affected (K.graph H) (K.graph A) p G)
  have hZ : 2 * (Z.card : ℝ) / Fintype.card X ≤ b - a := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    refine le_trans ?_ hs
    exact_mod_cast K.budget H ι A hu hd ha hb hG
  exact transmit _ _ (K.output_nonneg H J β γ ι) (K.output_nonneg A B β γ ι)
    S U T Z hg hZ (K.exterior H J β γ ι A B G he)

end Kit

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
