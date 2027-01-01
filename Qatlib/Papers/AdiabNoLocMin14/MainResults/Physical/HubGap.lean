/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TerminalPeak
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform inverse-square gaps when the terminal basis vector is weakly single-peaked

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


/-- The edges incident to one vertex contribute at most the full energy. -/
theorem incident (G : SimpleGraph V) [DecidableRel G.Adj] (hp : ∀ i, 0 < ψ i)
    (x : V) (f : V → ℝ) :
    ∑ i, costEdge G ψ f x i ≤ edgeForm G ψ f := by
  have e := internal_insert G ψ f (Finset.notMem_erase x Finset.univ)
  rw [Finset.insert_erase (Finset.mem_univ x),Finset.sum_erase_eq_sub (Finset.mem_univ x),
    show costEdge G ψ f x x = 0 by simp [costEdge],sub_zero] at e
  exact le_trans (le_add_of_nonneg_right (internal_nonneg (G := G) hp f _)) e.symm.le

/-- The anchor needs only a single edge from each other vertex when the terminal
single-peak condition is imposed. -/
theorem hub_mass (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hx : ∀ i, W x ≤ W i) (h : IsSinglePeaked G (Pi.single x (1:ℝ))) (hu : u ⬝ᵥ ψ = 0) :
    u ⬝ᵥ u ≤ (G.degree x:ℝ)*edgeForm G ψ (u/ψ) := by
  let f := u/ψ
  refine (anchored hp hu x).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (incident G hp x f) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i=x
  · subst i
    simp [costEdge]
  change ψ i^2*(f i-f x)^2 ≤ (G.degree x:ℝ)*costEdge G ψ f x i
  rw [costEdge,edge,ite_eq_left (universal_neighbors h i hi),sq (ψ i),
    sub_sq_comm (f x),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (universal_height he hp hx h hi) (hp i).le) (sq_nonneg _)

variable [Nontrivial V]

/-- An inverse degree gap at a minimum adjacent to every other vertex. -/
theorem hub_gap (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hx : ∀ i, W x ≤ W i) (h : IsSinglePeaked G (Pi.single x (1:ℝ))) :
    1/((Fintype.card V:ℝ)-1) ≤ separation G W := by
  have hn : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := V))
  obtain ⟨v,hv,hm,hg⟩ := second_direction G W ψ
  have hb := hub_mass he hp hx h hv
  rw [universal_degree h,reweighted he hp,lowest_of_pos he hp] at hb
  have hf := hb.trans (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hn.le))
  rw [div_le_iff₀ (sub_pos.mpr hn)]
  apply le_of_mul_le_mul_right _ hm
  linarith only [hf]

/-- With a unit final separation and a weakly single-peaked terminal vector, the
size-only lower bound holds without assumptions on the intermediate peak sets. -/
theorem closed_gap (hx : AtLeast W x 1) (h : IsSinglePeaked G (Pi.single x (1:ℝ)))
    (hs : s ∈ Icc (0:ℝ) 1) :
    1/(2*Fintype.card V*((Fintype.card V:ℝ)-1)) ≤ pathGap G W s := by
  have hn : 2 ≤ (Fintype.card V:ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card V from Fintype.one_lt_card)
  have hd : 0 < (Fintype.card V:ℝ)-1 := by linarith
  by_cases ht : 1/(2*Fintype.card V:ℝ) ≤ 1-s
  · have hr : s < 1 := sub_pos.mp (lt_of_lt_of_le (by positivity) ht)
    have hm : ∀ i, rescaled W s x ≤ rescaled W s i := fun i =>
      mul_le_mul_of_nonneg_left (minimal zero_le_one hx i)
        (div_nonneg hs.1 (sub_nonneg.mpr hr.le))
    have hc : G.Connected := by
      apply Descent.connected (W := W) (z := x)
      intro y hy
      exact ⟨x,(universal_neighbors h y hy).symm,by linarith [hx y hy]⟩
    have hg := hub_gap (state_eq _ _) (state_pos hc (rescaled W s)) hm h
    rw [rescaled_gap G W hr,div_mul_eq_div_div]
    exact (div_le_div_of_nonneg_right ht hd.le).trans
      (by rw [div_eq_mul_one_div (1-s)]
          exact mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hr.le))
  have he := (lt_div_iff₀ (by positivity : 0 < 2*(Fintype.card V:ℝ))).mp (lt_of_not_ge ht)
  have hl := late_bound (d := 1) (x := x) (W := W) G hs hx
  rw [universal_degree h] at hl
  refine le_trans (b := 1/2) ?_ (by linarith)
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
