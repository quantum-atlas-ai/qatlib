/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.PredicateFour.CSPFamily.SourceCSPFamily
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation of functions of independent constraint parameters

Swapping a block between two complete draws preserves their
joint probability even for nonidentical finite marginal laws.
The resulting factorization concerns the input instances only.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Dependence

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {P : Type} {m : ℕ}

/-- Dependence on just the indicated constraint indices. -/
def uses {α : Type} (S : Finset (Fin m)) (f : (Fin m → P) → α) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

/-- Substitute y on the selected coordinates of x. -/
def patch (S : Finset (Fin m)) (x y : Fin m → P) (i : Fin m) :=
  if i ∈ S then y i else x i

/-- Exchange the same coordinates symmetrically in a pair of draws. -/
def exchange (S : Finset (Fin m)) :
    ((Fin m → P) × (Fin m → P)) ≃ ((Fin m → P) × (Fin m → P)) :=
  let f (p : (Fin m → P) × (Fin m → P)) :=
    (patch S p.1 p.2,patch S p.2 p.1)
  have h : Function.Involutive f := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [f,patch,hi]
  ⟨f,f,h,h⟩

variable [Fintype P] [DecidableEq P] (p : Fin m → FinDist P)

/-- Joint mass of two independent draws is conserved exactly. -/
theorem patch_mass (S : Finset (Fin m)) (x y : Fin m → P) :
    (independentSampleLaw p).prob (patch S x y) * (independentSampleLaw p).prob (patch S y x) =
      (independentSampleLaw p).prob x * (independentSampleLaw p).prob y := by
  simp only [independentSampleLaw,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [patch,h,mul_comm]

/-- Disjoint index sets give zero covariance of arbitrary real
observables localized on them. -/
theorem independent {S T : Finset (Fin m)} {f g : (Fin m → P) → ℝ}
    (hf : uses S f) (hg : uses T g) (hd : Disjoint S T) :
    (independentSampleLaw p).expect (fun x => f x * g x) =
      (independentSampleLaw p).expect f * (independentSampleLaw p).expect g := by
  let L := independentSampleLaw p
  let F (z : (Fin m → P) × (Fin m → P)) :=
    (L.prob z.1 * L.prob z.2) * (f z.1 * g z.1)
  have he : ∑ z, F z = L.expect (fun x => f x * g x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [F,← Finset.sum_mul,← Finset.mul_sum,L.sum_one,mul_one]
  rw [← he,← (exchange (P := P) S).sum_comp F,Fintype.sum_prod_type]
  change _ = L.expect f * L.expect g
  unfold FinDist.expect
  rw [mul_comm,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h₁ : f (patch S x y) = f y := hf _ _ fun i hi => by simp [patch,hi]
  have h₂ : g (patch S x y) = g x := hg _ _ fun i hi => by
    have hn : i ∉ S := fun h => Finset.disjoint_left.mp hd h hi
    simp [patch,hn]
  change (L.prob (patch S x y) * L.prob (patch S y x)) * (f (patch S x y) * g (patch S x y)) = _
  rw [patch_mass p,h₁,h₂]
  change L.prob x * L.prob y * _ = _
  ring

end Qatlib.Papers.QAOACSP16.MainResults.Dependence
