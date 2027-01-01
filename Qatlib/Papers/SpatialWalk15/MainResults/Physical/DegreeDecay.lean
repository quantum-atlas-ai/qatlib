/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DegreeBits
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CoinDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quantitative bound on the characteristic function of a degree difference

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- The off-diagonal pairs containing i and avoiding j. -/
def exclusive (i j : V) :=
  Finset.univ.filter fun e : EdgeIndex V => i ∈ e.val ∧ j ∉ e.val

/-- At least n−2 independent single-site contributions are present. -/
theorem exclusive_many {i j : V} (h : i ≠ j) :
    Fintype.card V - 2 ≤ (exclusive i j).card := by
  let F := (Finset.univ : Finset V) \ {i,j}
  have hc : F.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    simp [h]
  have hv : ∀ k ∈ F, i ≠ k ∧ j ≠ k := by
    intro k hk
    simp only [F,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,not_or] at hk
    exact ⟨Ne.symm hk.1,Ne.symm hk.2⟩
  let f : ↥F → EdgeIndex V := fun k =>
    ⟨s(i,k.val),by simpa using (hv k.val k.property).1⟩
  have hf : Function.Injective f := by
    intro u v he
    exact Subtype.ext (step_injective i (congrArg Subtype.val he))
  have hm : ∀ k : ↥F, f k ∈ exclusive i j := by
    intro k
    simp [f,exclusive,Sym2.mem_iff,Ne.symm h,(hv k.val k.property).2]
  have he := Finset.card_le_card_of_injOn (s := Finset.univ) (t := exclusive i j) f
    (fun x _ => hm x) hf.injOn
  simpa [hc] using he

/-- Keep the n−2 single-site factors and bound all remaining factors by one.
The bit for the common edge contributes exactly zero to the degree difference. -/
theorem difference_product (p : unitInterval) {i j : V} (h : i ≠ j) (x : ℝ) :
    ‖cmean p (fun G => unitExp (x*(valence G i-valence G j)))‖ ≤
      ‖coinPhase p x‖^(Fintype.card V-2) := by
  rw [degree_character,norm_prod]
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ (exclusive i j))
    (fun _ _ => norm_nonneg _) (fun _ _ _ => coinPhase_le _ _)).trans ?_
  have he : ∀ e ∈ exclusive i j,
      ‖coinPhase p (x*(incident i e-incident j e))‖ = ‖coinPhase p x‖ := by
    intro e he
    obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp he).2
    simp [incident,hi,hj]
  rw [Finset.prod_congr rfl he,Finset.prod_const]
  exact pow_le_pow_of_le_one (norm_nonneg _) (coinPhase_le _ _) (exclusive_many h)

/-- Decay on all nonzero frequencies used by the finite Fourier test. -/
theorem degree_decay (hp : (p:ℝ) ≤ 1/2) {i j : V} (h : i ≠ j) (hx : |x| ≤ 1) :
    (1+((Fintype.card V-2:ℕ):ℝ)*((p:ℝ)*x^2/8)) *
      ‖cmean p (fun G => unitExp (x*(valence G i-valence G j)))‖^2 ≤ 1 := by
  have h₀ := p.2.1
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (difference_product p h x) 2) (by positivity)).trans ?_
  rw [← pow_mul,Nat.mul_comm, pow_mul]
  exact repeated_decay (sq_nonneg _) (by positivity) (coin_decay hp hx) _

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
