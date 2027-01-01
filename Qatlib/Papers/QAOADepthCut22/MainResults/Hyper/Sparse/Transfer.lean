/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Track
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A deterministic transfer from bounded-degree paths to the regular tree

The exponent on the degree may depend on the fixed depth. The path
length is chosen after that depth and degree, before the graph size.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular Sampling

variable {X V E : Type} [Fintype X] [DecidableEq X] [DecidableEq V]
  [Fintype E] [DecidableEq E] {k D p L : ℕ} {a b c : ℝ}
  {H : ℕ → E → Finset V} {J : ℕ → E → Bool} {A : ℕ → Finset (X → Bool)}

namespace Track

variable [Nonempty X] {ι : X ↪ V} (P : Track ι H J A k D p L a b c)
  (β γ : Fin p → ℝ)
include P

/-- The finite tree coefficient is bounded by a score cut on the
processed graphs with explicit slack. The hypotheses contain no
algorithmic performance assumption. -/
theorem transfer [Fintype V] [Nonempty E] [NeZero k]
    (hD : 0 < D) (hab : a < b) (hb : b < 1) {δ : ℝ}
    (hδ : 0 < δ) (hc : c + 2*δ ≤ 1)
    (hf : ∀ i ≤ L, ((faults (H i) p).card : ℝ) ≤ δ * Fintype.card E)
    (hsize : (↑(((k+1)*(D+1))^(p+p+1)) : ℝ) <
      (1 / (L+1:ℕ)) * δ^2 * Fintype.card E) :
    target k D (finiteValue k β γ D).re < c + 2*δ := by
  obtain ⟨W,F,fw,dw,ff,df,⟨K⟩⟩ := kit V E k D p
  by_contra! h
  have hl := P.loss β γ K hab hb
  have ht (i) (hi : i ∈ Finset.range (L+1)) :
      ∑ y ∈ (A i)ᶜ, K.output (H i) (J i) β γ ι y < (1:ℝ) / (L+1:ℕ) := by
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hm := K.baseline (H i) (J i) β γ (P.width i hi') (P.degree i hi') hD hc h
    refine K.lower_tail (c := c) _ _ β γ ι (P.width i hi') (P.degree i hi') (A i) ?_ hδ ?_ hsize
    · exact fun x hx => P.miss i hi' (x ∘ K.sites) hx
    · linarith only [hm,hf i hi']
  have hs := hl.trans_lt (Finset.sum_lt_sum_of_nonempty
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero L)) ht)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div,
    div_self (by positivity)] at hs
  exact lt_irrefl _ hs

end Track

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
