/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted labelings of rooted trees in the cluster expansion

[Bergamaschi2026AllToAllMixing], Lemma 3.10, equations (55)–(57), in
[arXiv:2606.26090v2](https://arxiv.org/abs/2606.26090v2).
The edge constraint restricts a child's label to a finite set determined by
its parent's label. A uniform bound on the mass of this set gives a bound
for each tree. A bound on the number of trees of each size then yields the
geometric majorant used in the convergence estimate.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.FastMixing26

/-- An ordered forest above a fixed root, represented by a first tree and a
forest of its siblings. The fixed root itself is outside the forest. -/
inductive RootedForest where
  | empty
  | branch (children siblings : RootedForest)
  deriving DecidableEq

namespace RootedForest

/-- The number of vertices whose labels are summed over. -/
def vertices : RootedForest → ℕ
  | .empty => 0
  | .branch children siblings => (children.vertices + siblings.vertices) + 1

/-- The sum of products of local weights over all valid labelings with
the given label on the fixed root. Different vertices may repeat a label. -/
def labelingMass {L : Type*} (adjacent : L → Finset L) (w : L → ℝ) :
    RootedForest → L → ℝ
  | .empty, _ => 1
  | .branch children siblings, root =>
    (∑ a ∈ adjacent root, w a * labelingMass adjacent w children a) *
      labelingMass adjacent w siblings root

/-- The total weight of valid labelings is nonnegative. -/
theorem labeling_mass_nonneg {L : Type*} (adjacent : L → Finset L) {w : L → ℝ}
    (hw : ∀ a, 0 ≤ w a) (T : RootedForest) (root : L) :
    0 ≤ T.labelingMass adjacent w root := by
  induction T generalizing root with
  | empty => simp [labelingMass]
  | branch children siblings hc hs =>
    exact mul_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (hc a)) (hs root)

/-- A bound `D` on the weight of admissible labels at each edge gives
the bound `D^m` for a rooted tree with `m` free vertices. -/
theorem labeling_mass_le_pow {L : Type*} (adjacent : L → Finset L) {w : L → ℝ}
    (hw : ∀ a, 0 ≤ w a) {D : ℝ} (hD : 0 ≤ D)
    (hrow : ∀ root, ∑ a ∈ adjacent root, w a ≤ D)
    (T : RootedForest) (root : L) :
    T.labelingMass adjacent w root ≤ D ^ T.vertices := by
  induction T generalizing root with
  | empty => simp [labelingMass, vertices]
  | branch children siblings hc hs =>
    have hchild :
        (∑ a ∈ adjacent root, w a * children.labelingMass adjacent w a) ≤
          D * D ^ children.vertices := by
      calc
        _ ≤ ∑ a ∈ adjacent root, w a * D ^ children.vertices :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hc a) (hw a)
        _ = (∑ a ∈ adjacent root, w a) * D ^ children.vertices := by
          rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hrow root) (pow_nonneg hD _)
    rw [labelingMass, vertices]
    calc
      _ ≤ (D * D ^ children.vertices) * D ^ siblings.vertices :=
        mul_le_mul hchild (hs root) (labeling_mass_nonneg adjacent hw siblings root)
          (mul_nonneg hD (pow_nonneg hD _))
      _ = _ := by rw [pow_succ, pow_add]; ring

end RootedForest

/-- If at most `4^(m+1)` tree shapes are used at size `m`, the total
labeling weight with the size factor `K m` is bounded by
`16 K D/(1-4D)^2`. The tree count and the representation of clusters
by tree labelings are independent of the labeling estimate. -/
theorem cluster_tree_majorant {L : Type*} (adjacent : L → Finset L) {w : L → ℝ}
    (hw : ∀ a, 0 ≤ w a) (root : L) {D K : ℝ} (hD : 0 ≤ D) (hSmall : 4 * D < 1)
    (hK : 0 ≤ K) (hrow : ∀ r, ∑ a ∈ adjacent r, w a ≤ D)
    (shapes : ℕ → Finset RootedForest)
    (hsize : ∀ m T, T ∈ shapes m → T.vertices = m)
    (hcount : ∀ m, (shapes m).card ≤ 4 ^ (m + 1)) :
    (∑' m : ℕ, K * m * ∑ T ∈ shapes m, T.labelingMass adjacent w root) ≤
      16 * K * D / (1 - 4 * D) ^ 2 := by
  let f (m : ℕ) := K * m * ∑ T ∈ shapes m, T.labelingMass adjacent w root
  have hq : ‖4 * D‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hGeo := (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left (4 * K)
  have hNonneg (m : ℕ) : 0 ≤ f m :=
    mul_nonneg (mul_nonneg hK (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun T _ => T.labeling_mass_nonneg adjacent hw root)
  have hLe (m : ℕ) : f m ≤ (4 * K) * ((m : ℝ) * (4 * D) ^ m) := by
    have hMass :
        (∑ T ∈ shapes m, T.labelingMass adjacent w root) ≤ (4 : ℝ) ^ (m + 1) * D ^ m := by
      calc
        _ ≤ ∑ _T ∈ shapes m, D ^ m := by
          apply Finset.sum_le_sum
          intro T hT
          simpa only [hsize m T hT] using T.labeling_mass_le_pow adjacent hw hD hrow root
        _ = ((shapes m).card : ℝ) * D ^ m := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount m) (pow_nonneg hD _)
    calc
      _ ≤ K * m * ((4 : ℝ) ^ (m + 1) * D ^ m) :=
        mul_le_mul_of_nonneg_left hMass (mul_nonneg hK (Nat.cast_nonneg m))
      _ = _ := by rw [pow_succ, mul_pow]; ring
  have hf : Summable f := Summable.of_nonneg_of_le hNonneg hLe hGeo.summable
  change (∑' m, f m) ≤ _
  calc
    _ ≤ ∑' m : ℕ, (4 * K) * ((m : ℝ) * (4 * D) ^ m) :=
      hf.tsum_le_tsum hLe hGeo.summable
    _ = _ := by rw [hGeo.tsum_eq]; ring

end Qatlib.Papers.FastMixing26
