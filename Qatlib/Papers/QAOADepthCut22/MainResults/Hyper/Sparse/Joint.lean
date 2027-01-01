/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Typical
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Threshold
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# One finite joint sample of signed sparse instances

Draw two independent lists of signed tuples. Copying any fixed set of
positions from the first list and the complement from the second leaves
the uniform distribution of a single list unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators

/-- One independent signed q-tuple, allowing repeated coordinates. -/
abbrev Signed (V : Type) (k : ℕ) := (Fin (k+1) → V) × Bool

/-- One coupled sample with two independent complete lists. -/
abbrev Joint (V E : Type) (k : ℕ) := (E → Signed V k) × (E → Signed V k)

variable {E V : Type} {k : ℕ}

/-- Tuple component of a signed instance. -/
def rows (z : E → Signed V k) (e : E) := (z e).1

/-- Spin sign carried by each tuple. -/
def marks (z : E → Signed V k) (e : E) := (z e).2

/-- Keep the first list on the common labels, using the second
independent list on all other labels. -/
def mix (P : E → Prop) [DecidablePred P] (z : Joint V E k) (e : E) :=
  if P e then z.1 e else z.2 e

/-- Swap the complementary positions between two signed samples. -/
def exchange (P : E → Prop) [DecidablePred P] : Equiv.Perm (Joint V E k) where
  toFun z := (mix P z,mix P z.swap)
  invFun z := (mix P z,mix P z.swap)
  left_inv z := by
    apply Prod.ext <;> funext e <;> by_cases h : P e <;> simp [mix,h]
  right_inv z := by
    apply Prod.ext <;> funext e <;> by_cases h : P e <;> simp [mix,h]

/-- The uniform average over a product is the iterated average. -/
theorem average_product {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product Finset.univ Finset.univ f

variable [Fintype V] [Nonempty V] [Fintype E] [DecidableEq E]

/-- The mixed sample has the same one-point marginal. -/
theorem marginal (P : E → Prop) [DecidablePred P] (f : (E → Signed V k) → ℝ) :
    (𝔼 z : Joint V E k, f (mix P z)) = 𝔼 w, f w := by
  rw [Fintype.expect_equiv (exchange P) (fun z => f (mix P z)) (fun z => f z.1) (fun _ => rfl)]
  simp only [average_product (fun z : Joint V E k => f z.1),Fintype.expect_const]

omit [Nonempty V] in
/-- Forgetting the independent sign bits gives uniform tuples. -/
theorem tuples_only (f : (E → Fin (k+1) → V) → ℝ) :
    (𝔼 z : E → Signed V k, f (rows z)) = 𝔼 T, f T := by
  let e := Equiv.arrowProdEquivProdArrow E (fun _ => Fin (k+1) → V) (fun _ => Bool)
  rw [Fintype.expect_equiv e (fun z => f (rows z)) (fun z => f z.1) (fun _ => rfl)]
  rw [average_product]
  simp only [Fintype.expect_const]

/-- The geometric tests hold at each fixed point of one common
interpolation, irrespective of the other points. -/
theorem geometry [Nonempty E] [DecidableEq V] (P : E → Prop) [DecidablePred P]
    {t p : ℕ} (hn : radius k (cutoff t) p * k ≤ Fintype.card V)
    (hm : Fintype.card E * (k+1) = t^4 * Fintype.card V) :
    (Fintype.card V : ℝ) * chance (fun z : Joint V E k => ¬ typical (rows (mix P z)) t p) ≤
      allowance k t p := by
  unfold chance
  rw [marginal P (fun w : E → Signed V k => flag (¬typical (rows w) t p))]
  rw [tuples_only (fun T : E → Fin (k+1) → V => flag (¬typical T t p))]
  exact typical_failure hn hm

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
