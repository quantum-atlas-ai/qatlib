/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.Sharpness.StoppingTree
public import Qatlib.Papers.Influence26.InfluenceBound.Defs
import Mathlib.Tactic

/-!
# Exact first-coordinate influence for the sequential stopping tree

A flip of the first bit changes the output exactly when the suffix is not all positive.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open Qatlib.Papers.Influence26 (Cube card_cube)
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs
open scoped BigOperators
noncomputable section

/-- The actual Boolean output of the tree, where a false bit represents a positive sign. -/
def stoppingAnswer (n : ℕ) (x : Cube (n+1)) : Bool :=
  (run x (firstOrAllPositiveTree n)).1

private theorem stopping_cons (n : ℕ) (b : Bool) (z : Cube n) :
    stoppingAnswer n (Fin.cons b z) = (if b then decide (z = fun _ => false) else true) := by
  classical
  rw [Bool.eq_iff_iff]
  have he : (∀ j, z j = false) ↔ z = fun _ => false :=
    ⟨fun h => funext h, fun h j => by rw [h]⟩
  simp only [stoppingAnswer, firstOrAllPositiveTree_accepts, Fin.cons_zero, Fin.cons_succ, he]
  cases b <;> simp

private theorem flip_first_cons (n : ℕ) (b : Bool) (z : Cube n) :
    InfluenceBound.flipSet (Fin.cons b z) {(0:Fin (n+1))} = Fin.cons (!b) z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [InfluenceBound.flipSet]

/-- Flipping the first bit changes the answer on every input except the two with an all-positive
suffix. Under the uniform law on n+1 bits its influence is exactly 1−2⁻ⁿ. -/
theorem stopping_first_influence (n : ℕ) :
    InfluenceBound.infl (stoppingAnswer n) 0 = 1 - (1/2 : ℝ)^n := by
  classical
  let z : Cube n := fun _ => false
  let u : Cube (n+1) := Fin.cons false z
  let v : Cube (n+1) := Fin.cons true z
  have uv : u ≠ v := by
    intro h
    have h0 := congrFun h 0
    simp [u,v] at h0
  have hs : (Finset.univ.filter (fun x : Cube (n+1) =>
          stoppingAnswer n (InfluenceBound.flipSet x {0}) ≠ stoppingAnswer n x)) =
      Finset.univ \ ({u,v} : Finset (Cube (n+1))) := by
    ext x
    obtain ⟨⟨b,w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective x
    change (Fin.cons b w : Cube (n+1)) ∈ (Finset.univ.filter _) ↔
      (Fin.cons b w : Cube (n+1)) ∈ (Finset.univ \ {u,v})
    cases b <;> by_cases h : w = (fun _ => false) <;>
      simp [flip_first_cons,stopping_cons,u,v,Fin.cons_inj,h,z]
  have hcard : (({u,v} : Finset (Cube (n+1))).card) = 2 := by simp [uv]
  unfold InfluenceBound.infl
  rw [hs,Finset.card_sdiff_of_subset (Finset.subset_univ _),hcard,Finset.card_univ,card_cube]
  have htwo : 2 ≤ (2:ℕ)^(n+1) := by
    rw [pow_succ]; have h : 0 < (2:ℕ)^n := by positivity
    omega
  rw [Nat.cast_sub htwo]
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_div, inv_pow, pow_succ]
  have hn : (2:ℝ)^n ≠ 0 := by positivity
  field_simp [hn]
  push_cast
  ring

/-- All nonleading coordinates can affect the answer only if the leading coordinate is
negative. Hence their flip influences are at most one half. -/
theorem stopping_other_influence_le_half (n : ℕ) (j : Fin (n+1)) (hj : j ≠ 0) :
    InfluenceBound.infl (stoppingAnswer n) j ≤ 1/2 := by
  classical
  let S := Finset.univ.filter (fun x : Cube (n+1) =>
    stoppingAnswer n (InfluenceBound.flipSet x {j}) ≠ stoppingAnswer n x)
  let heads := (Finset.univ : Finset (Cube n)).image (fun z => (Fin.cons true z : Cube (n+1)))
  have hsub : S ⊆ heads := by
    intro x hx
    have changeAt : stoppingAnswer n (InfluenceBound.flipSet x {j}) ≠ stoppingAnswer n x :=
      (Finset.mem_filter.mp hx).2
    obtain ⟨⟨b,z⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective x
    change stoppingAnswer n (InfluenceBound.flipSet (Fin.cons b z) {j}) ≠
      stoppingAnswer n (Fin.cons b z) at changeAt
    cases b with
    | false =>
      have hfalse : InfluenceBound.flipSet (Fin.cons false z) {j} 0 = false := by
        simp [InfluenceBound.flipSet, Ne.symm hj]
      have hy := (firstOrAllPositiveTree_accepts n _).2 (Or.inl hfalse)
      exact (changeAt (hy.trans (stopping_cons n false z).symm)).elim
    | true => exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have hcard : S.card ≤ 2^n := (Finset.card_le_card hsub).trans (by
    simpa [heads,card_cube] using
      (Finset.card_image_le : ((Finset.univ : Finset (Cube n)).image (fun z => (Fin.cons true z : Cube (n+1)))).card ≤ _))
  change (S.card:ℝ) / 2^(Fintype.card (Fin (n+1))) ≤ _
  rw [Fintype.card_fin]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(n+1))).2
  have h : (S.card:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hcard
  rw [pow_succ]; linarith

/-- With a nonempty suffix, the leading coordinate attains the maximum flip probability
among all coordinates of the stopping example. -/
theorem stopping_influence_is_maximum {n : ℕ} (hn : 0 < n) (j : Fin (n+1)) :
    InfluenceBound.infl (stoppingAnswer n) j ≤ InfluenceBound.infl (stoppingAnswer n) 0 := by
  by_cases e : j=0
  · exact e ▸ le_rfl
  · rw [stopping_first_influence]
    have drop : (1/2 : ℝ)^n ≤ 1/2 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) ≤ 1) (show 1 ≤ n by omega)
      simpa using h
    linarith [stopping_other_influence_le_half n j e]

end
end Qatlib.Papers.Influence26.Sharpness
