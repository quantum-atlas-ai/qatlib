/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Aggregate
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Triangles
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Literal

@[expose] public section

/-!
# Source hypotheses of the grid instances

Full-scope nondegeneracy holds for every possible table. Different
scopes intersect in at most one site. When d is at least three these
instances are explicitly outside the literal no-triple reading.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open PredicateFour.CSPFamily Dependence

variable {h s d m : ℕ} (e : Fin m ≃ Center h s × Fin d)
variable (hm : 0 < m) (hh : 3 ≤ h)

/-- A numbering of grid clauses exists for every positive pair of sizes. -/
theorem number (h : ℕ) (hs : 0 < s) (hd : 0 < d) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Fin m ≃ Center h s × Fin d) := by
  let c : Center h s := fun _ => ⟨0,hs⟩
  let _ : Nonempty (Center h s × Fin d) := ⟨c,⟨0,hd⟩⟩
  exact ⟨_,Fintype.card_pos,⟨(Fintype.equivFin _).symm⟩⟩

/-- The uniform arity, distinctness and typicality requirements of the source. -/
theorem hypotheses :
    (family e hm hh).Typical ∧ Function.Injective (scope e) ∧
    (∀ i, (scope e i).card = h+1) ∧
    (∀ i p x, ((family e hm hh).pred i p).val x = 0 ∨
      ((family e hm hh).pred i p).val x = 1) ∧
    (∀ i p, Walsh.coeff ((family e hm hh).pred i p).val (scope e i) ≠ 0) ∧
    ∀ i j, i ≠ j → (scope e i ∩ scope e j).card ≤ 1 :=
  ⟨typical e hm hh,distinct e (by omega),arity e,boolean e hm hh,top e hm hh,
    fun _ _ hne => overlap e hne⟩

/-- A high-degree center gives three pairwise intersecting labels.
This records the boundary of the literal interpretation of reference 5. -/
theorem excluded (hs : 0 < s) (hd : 3 ≤ d) : ¬ Arity.NoTriple (scope e) := by
  intro hn
  let c : Center h s := fun _ => ⟨0,hs⟩
  have he := Arity.degree_two hn (Sum.inl c)
  rw [center_degree] at he
  omega

/-- For s ≥ d the upper bound s is attained at a real auxiliary site. -/
theorem attained (hs : 0 < s) (hd : 0 < d) (hds : d ≤ s) :
    (family e hm hh).BoundedDegree s ∧
      ∃ v, (atVertex (scope e) v).card = s := by
  let c : Center h s := fun _ => ⟨0,hs⟩
  exact ⟨bound e hds,_,fiber e ⟨0,hd⟩ (first hh) c⟩

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
