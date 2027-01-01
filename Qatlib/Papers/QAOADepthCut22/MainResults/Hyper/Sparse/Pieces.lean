/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Joint

@[expose] public section

/-!
# Common and private clause lists at fixed counts

All energies are unnormalized signed sums. Finite reindexing identifies
a mask with a list of shared clauses and two lists of private clauses.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators

variable {V E : Type} {k : ℕ}

/-- Signed energy as a function of an assignment, for one list of
original sparse clauses. -/
def evaluate [Fintype E] (z : E → Signed V k) := energy (rows z) (marks z)

/-- Restriction of a list to a chosen collection of labels. -/
def part (P : E → Prop) (z : E → Signed V k) (e : Subtype P) := z e.val

variable [Fintype E] (P : E → Prop) [DecidablePred P]

/-- The energy decomposes exactly across a label partition. -/
theorem split_energy (z : E → Signed V k) :
    evaluate z = evaluate (part P z) + evaluate (part (fun e => ¬P e) z) := by
  funext x
  exact (Fintype.sum_subtype_add_sum_subtype P (fun e => term (rows z) (marks z) e x)).symm

/-- The second mixed energy uses precisely the same common list. -/
theorem mixed_energy (z : Joint V E k) :
    evaluate (mix P z) = evaluate (part P z.1) + evaluate (part (fun e => ¬P e) z.2) := by
  have h₁ : part P (mix P z) = part P z.1 := by
    funext e
    exact ite_eq_left e.property
  have h₂ : part (fun e => ¬P e) (mix P z) = part (fun e => ¬P e) z.2 := by
    funext e
    exact ite_eq_right e.property
  rw [split_energy P (mix P z),h₁,h₂]

variable [Fintype V] [DecidableEq E]

/-- Independence of two disjoint parts of a uniform clause list. -/
theorem split_mean
    (f : (Subtype P → Signed V k) → ({e // ¬ P e} → Signed V k) → ℝ) :
    (𝔼 z : E → Signed V k, f (part P z) (part (fun e => ¬P e) z)) =
      𝔼 y, 𝔼 w, f y w := by
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => Signed V k)
  rw [Fintype.expect_equiv e (fun z => f (part P z) (part (fun i => ¬P i) z))
    (fun z => f z.1 z.2) (fun _ => rfl),average_product]

/-- Uniform energy statistics depend on the cardinality of the label
type, with no assumption on a distinguished labeling. -/
theorem relabel (f : ((V → Bool) → ℝ) → ℝ) :
    (𝔼 z : E → Signed V k, f (evaluate z)) =
      𝔼 z : Fin (Fintype.card E) → Signed V k, f (evaluate z) := by
  let e := Fintype.equivFin E
  let u := Equiv.arrowCongr e.symm (Equiv.refl (Signed V k))
  refine (Fintype.expect_equiv u _ _ fun z => ?_).symm
  apply congrArg f
  funext x
  exact (Equiv.sum_comp e (fun i => term (rows z) (marks z) i x)).symm

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
