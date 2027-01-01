/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Commutators
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.FiniteData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact closed commutator graph and physical presentation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}
variable {z x₁ x₂ y₁ y₂ v₁ v₂ : Ambient} {A : Operator (Test δ)}

/-- The common Lie-domain vectors belong to both successive
product domains, with their predicted central output. -/
theorem bracket_test (hd : 0 < δ) (i j : Fin 3) (w : Test δ) :
    (includeTest δ w,rowAction i j (includeTest δ w)) ∈
      commGraph (groups hd i) (groups hd j) := by
  have hi := (basis_realized hd i).2.2.2
  have hj := (basis_realized hd j).2.2.2
  refine ⟨_,_,_,_,hi w,hj w,hi (basis δ j w),hj (basis δ i w),?_⟩
  change rowAction i j (includeTest δ w) =
    includeTest δ (basis δ i (basis δ j w)) - includeTest δ (basis δ j (basis δ i w))
  rw [← table_test,← map_sub]
  rfl

/-- The closure of every actual operator commutator is exactly
the bounded multiple of i prescribed by the three-dimensional
structure table, on the whole Hilbert space. -/
theorem closed_table (hd : 0 < δ) (i j : Fin 3) :
    closure (commGraph (groups hd i) (groups hd j)) =
      {p : Ambient × Ambient | p.2 = rowAction i j p.1} := by
  have hc : Continuous (rowAction i j) :=
    (continuous_const (y := (coefficient i j:ℂ))).smul
      ((continuous_const (y := Complex.I)).smul (continuous_id : Continuous (id : Ambient → Ambient)))
  apply Set.Subset.antisymm
  · apply closure_minimal _
      (isClosed_eq continuous_snd (hc.comp continuous_fst))
    rintro ⟨x,y⟩ h
    exact actual_commutator hd i j h
  rintro ⟨x,y⟩ (hy : y = rowAction i j x)
  subst y
  exact (ambient_dense hd).induction_on (p := fun u =>
    (u,rowAction i j u) ∈ closure (commGraph (groups hd i) (groups hd j))) x
      (isClosed_closure.preimage (continuous_id.prodMk hc))
      (fun w => subset_closure (bracket_test hd i j w))

/-- A single finite algebra model with skew-adjoint ambient
generators, the actual closed sum and all the actual closed
brackets. These statements concern the very same groups. -/
theorem full_data (hd : 0 < δ) (hb : δ ≤ 1) :
    Presented hd hb ∧
    (∀ i, SkewAdjointGraph (groups hd i)) ∧ SkewAdjointGraph target ∧
    closure (testGraph δ) = targetGraph ∧ closure (sumGraph hd) = targetGraph ∧
    (∀ i j, closure (commGraph (groups hd i) (groups hd j)) =
      {p : Ambient × Ambient | p.2 = rowAction i j p.1}) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ambient_model hd
  exact ⟨presented hd hb,h₀,h₁,h₂,h₃,closed_table hd⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
