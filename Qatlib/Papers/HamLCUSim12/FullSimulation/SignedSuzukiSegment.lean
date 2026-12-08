/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.MultiproductFormula
public import Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed.Theorem3

@[expose] public section

/-!
# A signed Suzuki multi-product simulation segment

For [ChildsWiebe2012], Section III, instantiate the signed circuit with the
actual Suzuki word at each node. Derive its Born failure bound from the
Suzuki errors, and count the elementary exponential payloads of the two
sign chains. The error bound on the successful block uses the moment
conditions of the chosen multi-product coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.FullSimulation

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Papers.HamLCUSim12.MultiproductFormula
open Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed
open Qatlib.Papers.HamLCUSim12.LCUDeferred

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Each branch of the signed circuit uses its own integer-node Suzuki word.
This counts the underlying exponential payloads over the positive and negative
chains; preparation, ancilla controls, and rotations are priced separately. -/
def segmentExponentialCount (hs : List (Matrix I I ℂ)) (s k : ℕ)
    (c : Fin (k + 1) → ℝ) (nodes : Fin (k + 1) → ℕ) (t : ℝ) : ℕ :=
  let size := fun q => (recursiveSuzukiWord hs s t (nodes q)).length
  (∑ q ∈ cwPositiveTerms k c, size q) + ∑ q ∈ cwNegativeTerms k c, size q

/-- With nonzero coefficients, the two sign chains charge each node word once. -/
theorem segment_exponential_count (hs : List (Matrix I I ℂ)) (s k : ℕ)
    (c : Fin (k + 1) → ℝ) (nodes : Fin (k + 1) → ℕ) (t : ℝ)
    (hc : ∀ q, c q ≠ 0) :
    segmentExponentialCount hs s k c nodes t =
      (∑ q, nodes q) * (2 * hs.length * 5 ^ s) := by
  classical
  let size := fun q => (recursiveSuzukiWord hs s t (nodes q)).length
  have hsign : cwNegativeTerms k c = Finset.univ.filter (fun q => ¬ 0 < c q) := by
    ext q
    simp only [cwNegativeTerms, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => not_lt_of_ge h.le
    · exact fun h => lt_of_le_of_ne (le_of_not_gt h) (hc q)
  change (∑ q ∈ cwPositiveTerms k c, size q) + (∑ q ∈ cwNegativeTerms k c, size q) = _
  rw [cwPositiveTerms, hsign, Finset.sum_filter_add_sum_filter_not]
  unfold size
  have hlen := (recursive_suzuki_length_and_mass I hs s).1
  simp only [recursiveSuzukiWord, List.length_flatten, List.map_replicate, List.length_map, hlen,
    List.sum_replicate, nsmul_eq_mul, Nat.cast_id, ← Finset.sum_mul]

/-- A Euclidean operator-norm certificate bounds the outcome amplitude mass on
every normalized complex input. -/
private theorem state_action_sq_le (A : Matrix I I ℂ) (ψ : QState I)
    (hψ : Normalized ψ) {d : ℝ} (hA : ‖A‖ ≤ d) :
    (∑ x, ‖(A *ᵥ ψ) x‖ ^ 2) ≤ d ^ 2 := by
  let toEuclidean := (EuclideanSpace.equiv I ℂ).symm
  have hs : ‖toEuclidean ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hψ
  have hn : ‖toEuclidean ψ‖ = 1 := by
    nlinarith [norm_nonneg (toEuclidean ψ)]
  have hmv : ‖toEuclidean (A *ᵥ ψ)‖ ≤ ‖A‖ * ‖toEuclidean ψ‖ :=
    Matrix.l2_opNorm_mulVec A (toEuclidean ψ)
  rw [hn, mul_one] at hmv
  have hsq := EuclideanSpace.norm_sq_eq (toEuclidean (A *ᵥ ψ))
  change ‖toEuclidean (A *ᵥ ψ)‖ ^ 2 = ∑ x, ‖(A *ᵥ ψ) x‖ ^ 2 at hsq
  rw [← hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hmv.trans hA) 2

/-- One verified signed multi-product segment on finite-dimensional skew-Hermitian
local generators (the Schrödinger generators `-iH_j`). The error applies to the
unnormalized multi-product before the coefficient-mass factor of the success
fiber. Born failure and the word length refer to the same instantiated circuit. -/
theorem signed_suzuki_segment (hs : List (Matrix I I ℂ))
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (s k : ℕ) (hk : 1 ≤ k)
    (c : Fin (k + 1) → ℝ) (nodes : Fin (k + 1) → ℕ) (hr : ∀ q, 0 < nodes q)
    (hc : ∀ q, c q ≠ 0) (hp : ∃ q, 0 < c q) (hn : ∃ q, c q < 0)
    (hmass : ∑ q, c q = 1)
    (hmom : ∀ j : ℕ, j < k → (∑ q, c q / (nodes q : ℝ) ^ (2 * (s + 1) + 2 * j)) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    let U := fun q => suzukiNode hs s (nodes q) t
    let V := multiproductOp hs s c nodes t
    let Δ := 2 * ∑ q, recursiveSuzukiError hs s t (nodes q)
    ‖V - NormedSpace.exp (t • hs.sum)‖ ≤
        (∑ q, |c q|) * subdivisionTail (recursiveSuzukiGenerators hs s) hs.sum (s + 1) k t ∧
      (∀ ψ : QState I, ∀ x : I,
        cwOutputCorrected k c U ψ (cwZero k, x) = (V *ᵥ ψ) x / (∑ q, |c q|)) ∧
      (∀ ψ : QState I, Normalized ψ →
        cwFailureProbCorrected k c U ψ ≤
          (k : ℝ) * Δ ^ 2 / 4 + 4 * paperKappa c / (paperKappa c + 1) ^ 2) ∧
      segmentExponentialCount hs s k c nodes t = (∑ q, nodes q) * (2 * hs.length * 5 ^ s) := by
  let U := fun q => suzukiNode hs s (nodes q) t
  let target := NormedSpace.exp (t • hs.sum)
  let err := fun q => recursiveSuzukiError hs s t (nodes q)
  let Δ := 2 * ∑ q, err q
  have hword (q : Fin (k + 1)) : U q ∈ Matrix.unitaryGroup I ℂ ∧ ‖U q - target‖ ≤ err q := by
    have h := recursive_suzuki_actual_simulation_and_cost I hs s (nodes q) t hhs (hr q)
    change (recursiveSuzukiWord hs s t (nodes q)).prod ∈ Matrix.unitaryGroup I ℂ ∧
      (recursiveSuzukiWord hs s t (nodes q)).length = _ ∧
      ‖(recursiveSuzukiWord hs s t (nodes q)).prod - target‖ ≤ err q at h
    simpa only [U, suzukiNode_eq_word_prod] using And.intro h.1 h.2.2
  have hnerr (q : Fin (k + 1)) : 0 ≤ err q := (norm_nonneg _).trans (hword q).2
  have hone (q : Fin (k + 1)) : ‖U q - target‖ ≤ ∑ j, err j :=
    (hword q).2.trans (Finset.single_le_sum (fun j _ => hnerr j) (Finset.mem_univ q))
  have hpair (q q' : Fin (k + 1)) : ‖U q - U q'‖ ≤ Δ := by
    calc
      _ = ‖(U q - target) + (target - U q')‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖U q - target‖ + ‖target - U q'‖ := norm_add_le _ _
      _ ≤ (∑ j, err j) + ∑ j, err j := by rw [norm_sub_rev target]; exact add_le_add (hone q) (hone q')
      _ = Δ := (two_mul _).symm
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans (hpair 0 0)
  have hsigned := theorem3_signed_lcu k I hk U (fun q => (hword q).1) c hc hp hn Δ hΔ
    (fun q q' ψ hψ => state_action_sq_le _ ψ hψ (hpair q q'))
  exact ⟨suzuki_multiproduct_full_defect_order hs s k c nodes hr hmass hmom t ht,
    hsigned.1, hsigned.2, segment_exponential_count hs s k c nodes t hc⟩

/-- The first nontrivial instance of Definition 1 uses the integer nodes one and
two. The two coefficients cancel the leading second-order Suzuki defect. -/
theorem fourth_order_signed_segment (hs : List (Matrix I I ℂ))
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (t : ℝ) (ht : 0 ≤ t) :
    ‖multiproductOp hs 0 ![-(1 : ℝ) / 3, 4 / 3] ![1, 2] t -
        NormedSpace.exp (t • hs.sum)‖ ≤
      (5 / 3 : ℝ) * subdivisionTailScale (recursiveSuzukiGenerators hs 0) hs.sum 1 1 t * t ^ 5 := by
  let c : Fin 2 → ℝ := ![-(1 : ℝ) / 3, 4 / 3]
  let r : Fin 2 → ℕ := ![1, 2]
  have hr : ∀ q, 0 < r q := by intro q; fin_cases q <;> norm_num [r]
  have hc : ∀ q, c q ≠ 0 := by intro q; fin_cases q <;> norm_num [c]
  have hp : ∃ q, 0 < c q := ⟨1, by norm_num [c]⟩
  have hn : ∃ q, c q < 0 := ⟨0, by norm_num [c]⟩
  have hsum : ∑ q, c q = 1 := by norm_num [Fin.sum_univ_two, c]
  have hmom (j : ℕ) (hj : j < 1) :
      (∑ q, c q / (r q : ℝ) ^ (2 * (0 + 1) + 2 * j)) = 0 := by
    obtain rfl : j = 0 := by omega
    norm_num [Fin.sum_univ_two, c, r]
  have he := (signed_suzuki_segment hs hhs 0 1 (by decide) c r hr hc hp hn hsum hmom t ht).1
  rw [subdivisionTail_eq_scale, abs_of_nonneg ht] at he
  calc
    _ ≤ (∑ q, |c q|) *
          (subdivisionTailScale (recursiveSuzukiGenerators hs 0) hs.sum 1 1 t * t ^ 5) := he
    _ = _ := by
      have hmass : ∑ q, |c q| = (5 / 3 : ℝ) := by norm_num [Fin.sum_univ_two, c]
      rw [hmass, mul_assoc]

end Qatlib.Papers.HamLCUSim12.FullSimulation
