/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CellSearch
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairedModes
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Search subspaces with a single marked direction

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}
variable {D : Diagram s d} {r : Label m → Fin s} {f : Vertex m → Fin d}


/-- Every state in the subspace has equal values at all marked vertices. -/
def EqualMarks (F : Finset (Vertex m)) (S : Submodule ℂ (Vec m)) :=
  ∀ x ∈ S, ∀ i ∈ F, ∀ j ∈ F, x i = x j

/-- An invariant search space containing the counting states and
having only one marked direction. -/
def OneMarkedDirection (F : Finset (Vertex m)) :=
  ∃ S : Submodule ℂ (Vec m), whole m ∈ S ∧ indicator F ∈ S ∧ EqualMarks F S ∧
    ∀ γ x, x ∈ S → op (generator F γ) x ∈ S

/-- All diagrams with a single marked color supply such a subspace,
even when the marked event itself contains many vertices. -/
theorem Realized.one_direction (h : Realized D r f) {c : Fin d} (hc : D.red = {c}) :
    OneMarkedDirection (D.marks f) := by
  have he : whole m ∈ D.space f := by
    refine ⟨groupedInput D.mass 1,?_⟩
    change colors f D.mass _ = whole m
    exact initial f h.positive (fun v => by simp [whole,ind_at])
  refine ⟨D.space f,he,?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := he
    refine ⟨op (oracle D.red) u,?_⟩
    change D.embed f u = whole m at hu
    change D.embed f (op (oracle D.red) u) = _
    rw [← D.project,hu]
    exact included (Finset.subset_univ _)
  · rintro _ ⟨g,rfl⟩ i hi j hj
    rw [Diagram.accepted,hc,Finset.mem_singleton] at hi hj
    change D.embed f g i = D.embed f g j
    rw [Diagram.embed_at,Diagram.embed_at,hi,hj]
  · rintro a _ ⟨g,rfl⟩
    exact ⟨op (D.reduced a) g,(h.search a g).symm⟩

/-- The free hopping matrix before adding the oracle. -/
def hopping (m : ℕ) (γ : ℝ) := (-(γ:ℂ)) • adjacency m

/-- The free evolution has an orthonormal physical eigenbasis. -/
theorem hopping_hermitian (m : ℕ) (γ : ℝ) : (hopping m γ).IsHermitian := by
  have ha := ((blocks_hermitian m).sub Matrix.isHermitian_one).add (matching_hermitian m)
  have hr : IsSelfAdjoint (-(γ:ℂ)) := by simp [IsSelfAdjoint,RCLike.star_def]
  exact ha.smul hr

/-- A free spectral gap forces every nonzero search component in the band
to have a nonzero projection on the marked direction. -/
theorem EqualMarks.detected {F : Finset (Vertex m)} {S : Submodule ℂ (Vec m)}
    (h : EqualMarks F S) (hf : 0 < F.card) {μ η : ℝ} (hp : 0 < η)
    (hd : ∀ e, Level (hopping m γ) e → η < |e-μ|) :
    Detected (generator_hermitian F γ) S μ η := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hf
  let g : Vec m →ₗ[ℂ] ℂ :=
    { toFun := fun x => x a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨g,?_⟩
  intro x hx hb hz
  have ho : op (oracle F) x = 0 := by
    ext1 v
    rw [oracle_at]
    by_cases hv : v ∈ F
    · rw [ite_eq_left hv,h x hx v hv a ha]
      exact hz
    rw [ite_eq_right hv]
    rfl
  refine hb.free hp (hopping_hermitian _ _) ?_ hd
  change op (hopping m γ - oracle F) x = _
  rw [map_sub,_root_.sub_apply,ho,sub_zero]

end Qatlib.Papers.WongMultimark16.Search.Physical
