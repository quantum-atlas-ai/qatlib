/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Pieces

@[expose] public section

/-!
# Fixed-count conditional laws for the two-instance tests

Starting from a common pair of independent lists, each mask gives
exactly the three independent samples with the corresponding counts.
This is an equality of probabilities, including when a count is zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators

/-- An event depending on two unnormalized classical energy functions. -/
abbrev Test (V : Type) := ((V → Bool) → ℝ) → ((V → Bool) → ℝ) → Prop

variable {V E : Type} [Fintype V] {k : ℕ}

/-- Probability conditioned on the numbers of common, first-private
and second-private clauses, respectively. -/
def slice (k : ℕ) (B : Test V) (r s u : ℕ) :=
  𝔼 z : Fin r → Signed V k, 𝔼 x : Fin s → Signed V k, 𝔼 y : Fin u → Signed V k,
    flag (B (evaluate z + evaluate x) (evaluate z + evaluate y))

/-- All summands of the mixture over counts are nonnegative. -/
theorem slice_nonneg (k : ℕ) (B : Test V) (r s u : ℕ) : 0 ≤ slice k B r s u :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => flag_nonneg _

variable [Fintype E] [DecidableEq E] (P : E → Prop) [DecidablePred P]

/-- Unused independent common-block coordinates in the second list
can be summed out without conditioning the remaining blocks. -/
theorem masked_mean [Nonempty V] (k : ℕ) (B : Test V) :
    chance (fun z : Joint V E k => B (evaluate z.1) (evaluate (mix P z))) =
      𝔼 z : Subtype P → Signed V k, 𝔼 x : {e // ¬ P e} → Signed V k,
        𝔼 y : {e // ¬ P e} → Signed V k,
          flag (B (evaluate z + evaluate x) (evaluate z + evaluate y)) := by
  unfold chance
  rw [average_product]
  let f (z : Subtype P → Signed V k) (x y : {e // ¬P e} → Signed V k) :=
    flag (B (evaluate z + evaluate x) (evaluate z + evaluate y))
  have h (u : E → Signed V k) :
      (𝔼 v : E → Signed V k, flag (B (evaluate u) (evaluate (mix P (u,v))))) =
       𝔼 y : {e // ¬P e} → Signed V k, f (part P u) (part (fun e => ¬P e) u) y := by
    have he (v : E → Signed V k) :
        flag (B (evaluate u) (evaluate (mix P (u,v)))) =
          f (part P u) (part (fun e => ¬P e) u) (part (fun e => ¬P e) v) := by
      rw [split_energy P u,mixed_energy]
    simp_rw [he]
    rw [split_mean P (fun _ y => f (part P u) (part (fun e => ¬P e) u) y),Fintype.expect_const]
  simp_rw [h]
  exact split_mean P (fun z x => 𝔼 y, f z x y)

/-- The anchor and any masked sample have the desired coupled law at
the corresponding counts. -/
theorem masked_slice [Nonempty V] (k : ℕ) (B : Test V) :
    chance (fun z : Joint V E k => B (evaluate z.1) (evaluate (mix P z))) =
      slice k B (Fintype.card (Subtype P)) (Fintype.card {e // ¬P e})
        (Fintype.card {e // ¬P e}) := by
  rw [masked_mean]
  let R := Subtype P
  let S := {e // ¬P e}
  let m := Fintype.card S
  let f (g h i : (V → Bool) → ℝ) := flag (B (g+h) (g+i))
  have h (g h : (V → Bool) → ℝ) :
      (𝔼 y : S → Signed V k, f g h (evaluate y)) =
      𝔼 y : Fin m → Signed V k, f g h (evaluate y) := relabel (f g h)
  let w (g h : (V → Bool) → ℝ) := 𝔼 y : Fin m → Signed V k, f g h (evaluate y)
  have h' (g : (V → Bool) → ℝ) :
      (𝔼 x : S → Signed V k, w g (evaluate x)) =
      𝔼 x : Fin m → Signed V k, w g (evaluate x) := relabel (w g)
  change (𝔼 z : R → Signed V k, 𝔼 x : S → Signed V k, 𝔼 y : S → Signed V k,
    f (evaluate z) (evaluate x) (evaluate y)) = _
  simp_rw [h]
  change (𝔼 z : R → Signed V k, 𝔼 x : S → Signed V k, w (evaluate z) (evaluate x)) = _
  simp_rw [h']
  exact relabel (E := R) (k := k) (fun g => 𝔼 x : Fin m → Signed V k, w g (evaluate x))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
