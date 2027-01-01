/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.NotTwice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual domains and graph closures of nested commutators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- A physical operator graph, optionally with a proper domain. -/
abbrev Relation := Set (Space × Space)

/-- A graph equal to a scalar operator on its actual domain,
containing every common-domain test. -/
def ScalarGraph (Γ : Relation) (c : ℂ) :=
  (∀ x y, (x,y) ∈ Γ → y = c • x) ∧
  (∀ w, (embed w,c • embed w) ∈ Γ)

/-- Such a graph closes to the bounded scalar operator. -/
theorem scalar_closure {Γ : Relation} {c : ℂ} (h : ScalarGraph Γ c) :
    closure Γ = {p : Space × Space | p.2 = c • p.1} := by
  have hc : Continuous (fun x : Space => c • x) :=
    (continuous_const (y := c)).smul (continuous_id : Continuous (id : Space → Space))
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_eq continuous_snd (hc.comp continuous_fst))
    rintro ⟨x,y⟩ hx
    exact h.1 x y hx
  rintro ⟨x,y⟩ (hy : y = c • x)
  subst y
  exact dense.induction_on (p := fun z => (z,c • z) ∈ closure Γ) x
    (isClosed_closure.preimage (continuous_id.prodMk hc))
    (fun w => subset_closure (h.2 w))

/-- The commutator with a physical generator on the whole
domain where both products exist. The argument graph is
used as given, with no intermediate closure. -/
def outerGraph (Γ : Relation) (i : Fin 2) : Relation :=
  {p | ∃ a b ab ba, Moves (physical i.castSucc) p.1 a ∧
    (p.1,b) ∈ Γ ∧ Moves (physical i.castSucc) b ab ∧ (a,ba) ∈ Γ ∧ p.2 = ab-ba}

/-- A derivative restricted by a scalar graph still respects
complex scaling. -/
theorem scalar_moves (h : Moves G z v) (c : ℂ) : Moves G (c • z) (c • v) := by
  unfold Moves
  simp only [map_smul]
  exact HasDerivAt.const_smul c h

/-- One more raw commutator of a scalar graph is zero on its
entire actual domain and acts on all the common tests. -/
theorem outer_zero {Γ : Relation} {c : ℂ} (h : ScalarGraph Γ c) (i : Fin 2) :
    ScalarGraph (outerGraph Γ i) 0 := by
  constructor
  · rintro x y ⟨a,b,ab,ba,ha,hb,hab,hba,hy⟩
    have he := h.1 x b hb
    change b = c • x at he
    subst b
    change y = ab-ba at hy
    rw [hy,HasDerivAt.unique hab (scalar_moves ha c),h.1 _ _ hba,sub_self,zero_smul]
  intro f
  have h₁ := (realized i.castSucc).1.2.2.2 f
  exact ⟨_,_,_,_,h₁,h.2 f,scalar_moves h₁ c,h.2 _,by simp⟩

/-- At depth two the full unclosed product difference equals
the signed central scalar on its domain. -/
theorem pair_scalar (i j : Fin 3) :
    ScalarGraph (bracketGraph i j) ((coefficient i j:ℂ)*Complex.I) := by
  simp only [ScalarGraph,mul_smul]
  exact ⟨fun _ _ h => full_bracket _ _ h,graph_member _ _⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
