/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Lie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The structure identities on the actual ambient operator graphs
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

/-- The commutator on the full intersection of the two
ambient product domains, before taking a closure. -/
def bracketGraph (i j : Fin 3) : Set (Space × Space) :=
  {p | ∃ a b ab ba,
    Moves (physical i) p.1 a ∧ Moves (physical j) p.1 b ∧
    Moves (physical i) b ab ∧ Moves (physical j) a ba ∧ p.2 = ab-ba}

/-- Scalar output specified by the same finite structure table,
independently on the whole Hilbert direct sum. -/
def answer (i j : Fin 3) (x : Space) := (coefficient i j:ℂ) • (Complex.I • x)

/-- On all of its actual domain the commutator equals
the prescribed scalar operator. -/
theorem full_bracket (i j : Fin 3) (h : (z,v) ∈ bracketGraph i j) : v = answer i j z := by
  obtain ⟨a,b,ab,ba,ha,hb,hab,hba,he⟩ := h
  change v = ab-ba at he
  rw [he]
  apply lp.ext
  funext n
  apply actual_commutator (pos n) i j
  exact ⟨a n,b n,ab n,ba n,at_component (U := fun k => groups (pos k) i) ha n,
    at_component (U := fun k => groups (pos k) j) hb n,
    at_component (U := fun k => groups (pos k) i) hab n,
    at_component (U := fun k => groups (pos k) j) hba n,rfl⟩

/-- The common algebraic domain lies in every actual product
domain and gives exactly the indicated bracket value. -/
theorem graph_member (i j : Fin 3) (w : Domain) : (embed w,answer i j (embed w)) ∈
    bracketGraph i j := by
  have hi := (realized i).1.2.2.2
  have hj := (realized j).1.2.2.2
  have hg : (embed w,embed (generator i (generator j w)) - embed (generator j (generator i w))) ∈
      bracketGraph i j :=
    ⟨_,_,_,_,hi w,hj w,hi (generator j w),hj (generator i w),rfl⟩
  rwa [← full_bracket i j hg]

/-- The graph closure of every commutator is the bounded
operator prescribed by the original three structure rows. -/
theorem closed_brackets (i j : Fin 3) :
    closure (bracketGraph i j) = {p : Space × Space | p.2 = answer i j p.1} := by
  have hc : Continuous (answer i j) :=
    (continuous_const (y := (coefficient i j:ℂ))).smul
      ((continuous_const (y := Complex.I)).smul (continuous_id : Continuous (id : Space → Space)))
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_eq continuous_snd (hc.comp continuous_fst))
    rintro ⟨x,y⟩ h
    exact full_bracket i j h
  rintro ⟨x,y⟩ (hy : y = answer i j x)
  subst y
  exact dense.induction_on (p := fun u => (u,answer i j u) ∈ closure (bracketGraph i j)) x
    (isClosed_closure.preimage (continuous_id.prodMk hc))
    (fun w => subset_closure (graph_member i j w))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
