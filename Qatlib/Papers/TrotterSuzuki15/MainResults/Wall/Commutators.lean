/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual full-domain commutators agree with the Lie table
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

/-- Full operator commutator graph. The input belongs to both
product domains, with the two iterated derivatives taken in
the ambient Hilbert norm. -/
def commGraph (U V : ℝ → Gate Ambient) : Set (Ambient × Ambient) :=
  {p | ∃ a b ab ba, Velocity U p.1 a ∧ Velocity V p.1 b ∧
    Velocity U b ab ∧ Velocity V a ba ∧ p.2 = ab-ba}

/-- The bounded central output of the structure table. -/
def rowAction (i j : Fin 3) (x : Ambient) := (coefficient i j:ℂ) • (Complex.I • x)

/-- Restricting the bounded central output to the common domain
gives the exact bracket there. -/
theorem table_test (i j : Fin 3) (u : Test δ) :
    includeTest δ (ad (basis δ i) (basis δ j) u) = rowAction i j (includeTest δ u) := by
  rw [pair,LinearMap.smul_apply,central_eval,← Complex.coe_smul,map_smul,map_smul]
  rfl

/-- The bounded row action is skew on all inputs. -/
theorem row_skew (i j : Fin 3) (x z : Ambient) :
    inner ℂ x (rowAction i j z) = -inner ℂ (rowAction i j x) z := by
  rw [rowAction,rowAction,inner_smul_right,inner_smul_right,inner_smul_left,
    inner_smul_left,Complex.conj_ofReal,Complex.conj_I]
  ring

/-- The adjoint pairing of the full commutator against the
algebraic tests. No equality of unbounded product domains
is assumed. -/
theorem weak_bracket {B : Operator (Test δ)} (hu : Realizes A U) (hv : Realizes B V)
    (h : (z,v₁) ∈ commGraph U V) (w : Test δ) :
    inner ℂ (includeTest δ w) v₁ = -inner ℂ (includeTest δ (ad A B w)) z := by
  obtain ⟨a,b,ab,ba,ha,hb,hab,hba,he⟩ := h
  change v₁ = ab-ba at he
  have h₁ := eq_neg_of_add_eq_zero_right (weak_pair hu hab w)
  have h₂ := eq_neg_of_add_eq_zero_right (weak_pair hv hba w)
  have h₃ := eq_neg_of_add_eq_zero_right (weak_pair hv hb (A w))
  have h₄ := eq_neg_of_add_eq_zero_right (weak_pair hu ha (B w))
  rw [he,inner_sub_right,h₁,h₂,h₃,h₄,show ad A B w = A (B w) - B (A w) by rfl,
    map_sub,inner_sub_left]
  ring

/-- On every common product-domain input the actual ambient
commutator already equals its table value. -/
theorem actual_commutator (hd : 0 < δ) (i j : Fin 3)
    (h : (z,v₁) ∈ commGraph (groups hd i) (groups hd j)) :
    v₁ = rowAction i j z := by
  have he (x : Ambient) : inner ℂ x v₁ = inner ℂ x (rowAction i j z) := by
    refine (ambient_dense hd).induction_on (p := fun x =>
      inner ℂ x v₁ = inner ℂ x (rowAction i j z)) x
        (isClosed_eq (continuous_id.inner continuous_const)
          (continuous_id.inner continuous_const)) (fun w => ?_)
    rw [weak_bracket (basis_realized hd i) (basis_realized hd j) h w,table_test,row_skew]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,he,sub_self]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
