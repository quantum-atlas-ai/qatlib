/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TwoSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Switch a chord with a distant occupied edge

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}


omit [Fintype V] [DecidableEq V] in
/-- Every witnessed path stays valid after adding edges. -/
theorem extends_path (h : G ≤ A) (hr : reaches G i R v) : reaches A i R v := by
  induction R generalizing v with
  | zero => exact hr
  | succ R ih =>
    rw [reaches] at hr
    rcases hr with hv|⟨u,hu,he⟩
    · exact further (ih hv) (by omega)
    exact step (ih hu) (h he)

omit [Fintype V] [DecidableEq V] in
/-- If x is outside the ball enlarged by two steps, the switch
is valid for any second edge incident to x. -/
theorem valid_far (hu : reaches G i R u) (hv : reaches G i R v)
    (hx : ¬reaches G i (R+2) x) (he : G.Adj u v) (hf : G.Adj x y) :
    Valid G u v x y := by
  have hx₁ : ¬ reaches G i (R+1) x := fun h => hx (further h (by omega))
  have hy₁ : ¬ reaches G i (R+1) y := fun h => hx (step h hf.symm)
  have h₁ : u ≠ x := fun h => hx₁ (further (h ▸ hu) (by omega))
  have h₂ : v ≠ x := fun h => hx₁ (further (h ▸ hv) (by omega))
  have h₃ : v ≠ y := fun h => hy₁ (further (h ▸ hv) (by omega))
  have hn : removed G u v x y ≤ G :=
    ((erase G u v).deleteEdges_le _).trans (G.deleteEdges_le _)
  refine ⟨he,erase_adj.mpr ⟨hf,?_⟩,h₁,h₃,fun h => hx₁ (step hu (hn h)),?_⟩
  · rw [ne_eq,Sym2.eq_iff]
    exact fun h => h.elim (fun t => h₁ t.1.symm) (fun t => h₂ t.1.symm)
  rw [put,sup_adj,edge_adj]
  rintro (h|⟨h,_⟩)
  · exact hy₁ (step hv (hn h))
  exact h.elim (fun t => he.ne t.1.symm) (fun t => h₂ t.1)

omit [Fintype V] [DecidableEq V] in
/-- After the switch, the former chord endpoints remain within the
original radius. Each new edge starts at one of these endpoints. -/
theorem redirect (h : chord G i R) (hx : ¬reaches G i (R+2) x) (hf : G.Adj x y) :
    ∃ u v, Valid G u v x y ∧ reaches (swapped G u v x y) i R u ∧
      reaches (swapped G u v x y) i R v := by
  obtain ⟨u,v,he,hu,hv⟩ := h
  have h₁ : erase G u v ≤ G := G.deleteEdges_le _
  have h₂ : ¬ reaches (erase G u v) i R x :=
    fun ht => hx (further (extends_path h₁ ht) (by omega))
  exact ⟨u,v,valid_far (extends_path h₁ hu) (extends_path h₁ hv) hx he hf,
    extends_path (keeps _ _ _ _ _) (erase_preserves y h₂ hu),
    extends_path (keeps _ _ _ _ _) (erase_preserves y h₂ hv)⟩

omit [DecidableEq V] in
/-- Any positive-degree sample has a neighbor at each distant vertex. -/
theorem UniformDegree.neighbor (h : UniformDegree G k) (hk : 0 < k) (x : V) :
    ∃ y, G.Adj x y := by
  have hn := h x
  rw [← neighbor_count] at hn
  have hp : 0 < (G.neighborFinset x).card := by exact_mod_cast (by
    rw [hn]; positivity : (0:ℝ) < (G.neighborFinset x).card)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hp
  rw [mem_neighborFinset] at hy
  exact ⟨y,hy⟩

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
