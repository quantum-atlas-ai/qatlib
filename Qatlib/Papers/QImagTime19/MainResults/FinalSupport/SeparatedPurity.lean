/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.EntryProduct
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Purity

@[expose] public section

/-!
# Purity cannot stay large on many separated impure sites

The ideal product of the one-site marginals has multiplicative
purity. The absolute error in comparing the actual entries with
those of this product is summed over the selected register only.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SeparatedPurity

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.EntryProduct
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Purity

variable {N d : ℕ} {S : Finset (Fin N)} {ψ : State (Bits N)}
    {p : Fin N ↪ (Fin d → ℤ)} {C v η : ℝ}

/-- Squaring the entries of the product state and summing over all
pairs of bit strings separates into a product of one-site sums. -/
theorem product (ψ : State (Bits N)) (S : Finset (Fin N)) :
    mass (independent ψ S) = ∏ i ∈ S, mass (qubit ψ i) := by
  rw [← Finset.prod_coe_sort S]
  simp only [mass, independent,Matrix.of_apply,norm_prod,← Finset.prod_pow]
  rw [Fintype.prod_sum (κ := fun _ : S => Bool)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : S => Bool)]

private theorem increase {x y : ℂ} {a : ℝ} (hx : ‖x‖ ≤ 1)
    (he : ‖x - y‖ ≤ a) : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * a := by
  have hb := (norm_sub_norm_le x y).trans he
  have ha := (norm_nonneg _).trans he
  nlinarith [sq_nonneg (‖x‖ - ‖y‖),mul_le_mul_of_nonneg_left hb (norm_nonneg x),
    mul_le_mul_of_nonneg_right hx ha]

/-- Eight per site per ordered pair of basis states suffices after
factoring out the correlation decay. -/
def scale (r : ℕ) : ℝ := 2^r * (2^r * (8 * r))

/-- A separated collection has nearly the purity of the product of
the individual physical marginals. -/
theorem compare (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hv : 0 ≤ v) (hs : Separated p v S) :
    mass (LatticeSupport.marginal S ψ) ≤ mass (independent ψ S) +
      scale S.card * Real.exp (-v / C) := by
  let a := 4 * S.card * Real.exp (-v / C)
  calc
    _ ≤ ∑ x, ∑ y, (‖independent ψ S x y‖ ^ 2 + 2 * a) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      obtain ⟨hx,he⟩ := EntryProduct.bound hψ hc hv hs x y
      exact increase hx he
    _ = _ := by
      simp only [mass,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        LatticeSupport.marginal_size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,scale,a]
      ring

/-- Any separated set consisting entirely of sites that fail the
purity test must pass this scalar inequality. -/
theorem obstruction (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hv : 0 ≤ v) (hs : Separated p v S) (hb : ∀ i ∈ S, ¬ PureEnough η ψ i) :
    1 - Real.exp (-1 / C) ≤ (1 - η)^S.card + scale S.card * Real.exp (-v / C) := by
  refine (Purity.floor hψ hc S).trans ((compare hψ hc hv hs).trans ?_)
  rw [product]
  apply add_le_add_left
  calc
    _ ≤ ∏ _i ∈ S, (1-η) := Finset.prod_le_prod₀
      (f := fun i => mass (qubit ψ i)) (fun _ _ => by unfold mass; positivity)
      (fun i hi => Purity.bad hψ (hb i hi))
    _ = _ := by rw [Finset.prod_const]

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SeparatedPurity
