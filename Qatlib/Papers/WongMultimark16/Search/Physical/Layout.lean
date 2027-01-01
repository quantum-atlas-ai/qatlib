/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Indicator
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexAction
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexFlat
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The marked rows and the directed bridge positions

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- A family of active cliques with k marked vertices in each, and
none elsewhere. Bridge positions need not agree in different rows. -/
def Layout (R : Finset (Label m)) (F : Finset (Vertex m)) (k : ℕ) :=
  ∀ i : Label m, (Finset.univ.filter (fun j : Arm i => (⟨i,j⟩ : Vertex m) ∈ F)).card =
    if i ∈ R then k else 0

/-- The union of the active cliques, including the marked vertices. -/
def rows (R : Finset (Label m)) : Finset (Vertex m) := Finset.univ.filter (fun v => v.1 ∈ R)

/-- The columns opposite the active cliques. -/
def back (R : Finset (Label m)) : Finset (Vertex m) :=
  Finset.univ.filter (fun v => v.2.val ∈ R)

/-- The reverse of each marked edge, counted as a vertex. -/
def reverseSet (F : Finset (Vertex m)) := F.image flip

/-- Reading the first component decides membership in an active clique. -/
theorem in_rows : v ∈ rows R ↔ v.1 ∈ R := by simp [rows]

/-- The second component determines membership in the opposite columns. -/
theorem in_back : v ∈ back R ↔ v.2.val ∈ R := by simp [back]

/-- Reversing the order of the endpoints preserves the set size. -/
theorem reverse_card (F : Finset (Vertex m)) : (reverseSet F).card = F.card :=
  Finset.card_image_of_injective _ (reversal m).injective

/-- Membership in the reversed support. -/
theorem in_reverse : v ∈ reverseSet F ↔ flip v ∈ F := by
  rw [reverseSet,Finset.mem_image]
  exact ⟨fun ⟨u,hu,e⟩ => by rw [← e,Simplex.flip_flip]; exact hu,fun h => ⟨flip v,h,rfl⟩⟩

/-- The active cliques contain every mark. -/
theorem Layout.subset (h : Layout R F k) : F ⊆ rows R := by
  rintro ⟨i,j⟩ he
  rw [in_rows]
  change i ∈ R
  by_contra hn
  have h₀ := h i
  rw [ite_eq_right hn] at h₀
  exact (Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,he⟩⟩).ne' h₀

/-- Sum the marking counts over the physical cliques. -/
theorem Layout.count (h : Layout R F k) : F.card = R.card*k := by
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  simp only [Finset.card_filter] at ht
  rw [← Fintype.sum_sigma (fun v : Vertex m => if v ∈ F then (1:ℕ) else 0)] at ht
  simpa using ht

/-- Each active row contains exactly M vertices. -/
theorem rows_card (R : Finset (Label m)) : (rows R).card = R.card*m := by
  have h : Layout R (rows R) m := by
    intro i
    by_cases hi : i ∈ R <;> simp [in_rows,hi]
  exact h.count

/-- The opposite column union has the same cardinality. -/
theorem back_card (R : Finset (Label m)) : (back R).card = R.card*m := by
  have he : back R = reverseSet (rows R) := by
    ext v
    rw [in_back,in_reverse,in_rows]
    rfl
  rw [he,reverse_card,rows_card]

end Qatlib.Papers.WongMultimark16.Search.Physical
