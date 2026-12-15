/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QQueryIntro25.MainResults.HybridMethod
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability

@[expose] public section

/-!
# Query weight and block sensitivity

For the finite-workspace bit oracle, we square the cumulative hybrid estimate
using Cauchy–Schwarz. The weights are Born masses of disagreement fibers, and
the final-state separation is measured in the complex Euclidean norm.
Summing the resulting lower bounds over disjoint sensitive blocks gives the
constant in [Hamoudi2025QueryIntro], Proposition 15. The model is a unitary
query circuit with a normalized starting state and a final Boolean decision event.

See [the original paper](https://arxiv.org/abs/2508.08852v1).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QQueryIntro25.MainResults

open Qatlib.Papers.QQueryIntro25.MainResults
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped BigOperators

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- The squared form of the disagreement-weight estimate of [Hamoudi2025QueryIntro],
Corollary 11. If the final Euclidean distance is at least `1/3`, then the
mean pre-query disagreement mass is at least `1/(36*T^2)` for `T > 0`.
The product form also rules out such separation with zero queries. -/
theorem query_count_mul_sum_disagreement_mass (x y : I → Bool)
    (C : Circuit ((I × Bool) × W)) (ψ : QState ((I × Bool) × W))
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hfinal : (1 / 3 : ℝ) ≤
      ‖toEuclidean_fromVec
        (Run (workspaceBitOracle x) C ψ - Run (workspaceBitOracle y) C ψ)‖) :
    (1 / 36 : ℝ) ≤ (QueryCount C : ℝ) *
      ((oracleQueryInputs x C ψ).map
        (fun φ => MeasureProb φ (disagreeFiber (W := W) x y))).sum := by
  let L := oracleQueryInputs x C ψ
  let mass := fun φ => MeasureProb φ (disagreeFiber (W := W) x y)
  have hlen : L.length = QueryCount C := (oracle_query_inputs_accounting x C ψ hC hψ).1
  have hlower : (1 / 6 : ℝ) ≤ ∑ t : Fin L.length, Real.sqrt (mass (L.get t)) := by
    have h := corollary11_query_weight_lower_bound x y C ψ hC hfinal
    change (1 / 6 : ℝ) ≤ (L.map (fun φ => Real.sqrt (mass φ))).sum at h
    conv at h => rhs; rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn]
    exact h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L.length))
    (fun _ => (1 : ℝ)) (fun t => Real.sqrt (mass (L.get t)))
  have hmass (t : Fin L.length) : 0 ≤ mass (L.get t) := measureProb_nonneg _ _
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Real.sq_sqrt (hmass _)] at hcs
  have hsum : (L.map mass).sum = ∑ t : Fin L.length, mass (L.get t) := by
    conv_lhs => rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn]
    rfl
  change (1 / 36 : ℝ) ≤ (QueryCount C : ℝ) * (L.map mass).sum
  rw [hsum, ← hlen]
  exact (by norm_num : (1 / 36 : ℝ) = (1 / 6 : ℝ) ^ 2).le.trans
    ((pow_le_pow_left₀ (by norm_num) hlower 2).trans hcs)

/-- A pairwise disjoint family of sensitive blocks at one input has at most
`36*T^2` members for a circuit with `T` queries and worst-case success at least
`2/3`. Each flip is compared to the same run at the reference input. -/
theorem sensitive_blocks_card_le_query_count_sq {n : ℕ} (f : (Fin n → Bool) → Bool)
    (C : Circuit ((Fin n × Bool) × W)) (ψ : QState ((Fin n × Bool) × W))
    (E : Finset ((Fin n × Bool) × W)) (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hsuccess : ∀ z, (2 / 3 : ℝ) ≤ MeasureProb (Run (workspaceBitOracle z) C ψ)
      (if f z then E else Eᶜ))
    (x : Fin n → Bool) (blocks : Finset (Finset (Fin n)))
    (hsensitive : ∀ B ∈ blocks, BlockSensitive f x B)
    (hdisjoint : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → A ∩ B = ∅) :
    blocks.card ≤ 36 * QueryCount C ^ 2 := by
  classical
  let L := oracleQueryInputs x C ψ
  let fiber := workspaceMarkFiber (I := Fin n) (W := W)
  obtain ⟨hlen, hnorm⟩ := oracle_query_inputs_accounting x C ψ hC hψ
  have hweight (B : Finset (Fin n)) (hB : B ∈ blocks) :
      (1 / 36 : ℝ) ≤ (QueryCount C : ℝ) * ∑ t : Fin L.length,
        MeasureProb (L.get t) (fiber B) := by
    let y := flipBlock x B
    have hxy : f x ≠ f y := hsensitive B hB
    let F := if f x then E else Eᶜ
    have hy : (2 / 3 : ℝ) ≤ MeasureProb (Run (workspaceBitOracle y) C ψ) Fᶜ := by
      have heq : (if f y then E else Eᶜ) = Fᶜ := by
        cases hx : f x <;> cases hy : f y <;> simp_all [F]
      exact heq ▸ hsuccess y
    have hfiber : disagreeFiber (W := W) x y = fiber B := by
      ext p
      simp only [disagreeFiber, fiber, workspaceMarkFiber, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hp : p.1.1 ∈ B <;> cases hb : x p.1.1 <;> simp [y, flipBlock, hp, hb]
    have h := query_count_mul_sum_disagreement_mass x y C ψ hC hψ
      (theorem10_final_condition x y C ψ F hC hψ (hsuccess x) hy)
    rw [hfiber] at h
    change (1 / 36 : ℝ) ≤ (QueryCount C : ℝ) *
      (L.map (fun φ => MeasureProb φ (fiber B))).sum at h
    conv at h => rhs; arg 2; rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn]
    exact h
  have hmass (t : Fin L.length) :
      ∑ B ∈ blocks, MeasureProb (L.get t) (fiber B) ≤ 1 := by
    have hd : (blocks : Set (Finset (Fin n))).PairwiseDisjoint fiber := by
      intro A hA B hB hne
      refine Finset.disjoint_left.mpr fun p hpA hpB => ?_
      have hp : p.1.1 ∈ A ∩ B := Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hpA).2, (Finset.mem_filter.mp hpB).2⟩
      simp only [hdisjoint A hA B hB hne, Finset.notMem_empty] at hp
    simp only [MeasureProb, ← Finset.sum_biUnion hd]
    exact measureProb_le_one (hnorm (L.get t) (List.get_mem L t)).1 _
  have hbound : (blocks.card : ℝ) / 36 ≤ (QueryCount C : ℝ) ^ 2 := by
    calc
      (blocks.card : ℝ) / 36 = ∑ _ ∈ blocks, (1 / 36 : ℝ) := by
        simp [div_eq_mul_inv]
      _ ≤ ∑ B ∈ blocks, (QueryCount C : ℝ) *
          ∑ t : Fin L.length, MeasureProb (L.get t) (fiber B) :=
        Finset.sum_le_sum fun B hB => hweight B hB
      _ = (QueryCount C : ℝ) * ∑ t : Fin L.length,
          ∑ B ∈ blocks, MeasureProb (L.get t) (fiber B) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ (QueryCount C : ℝ) * ∑ _ : Fin L.length, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hmass t) (Nat.cast_nonneg _)
      _ = (QueryCount C : ℝ) ^ 2 := by simp [L, hlen, pow_two]
  exact_mod_cast (show (blocks.card : ℝ) ≤ 36 * (QueryCount C : ℝ) ^ 2 by linarith)

/-- Every finite-workspace unitary bit-query circuit that computes a total
Boolean function with probability at least `2/3` on every input uses at least
`sqrt(bs(f))/6` queries. This is [Hamoudi2025QueryIntro], Proposition 15. -/
theorem sqrt_block_sensitivity_div_six_le_query_count {n : ℕ} (f : (Fin n → Bool) → Bool)
    (C : Circuit ((Fin n × Bool) × W)) (ψ : QState ((Fin n × Bool) × W))
    (E : Finset ((Fin n × Bool) × W)) (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hsuccess : ∀ z, (2 / 3 : ℝ) ≤ MeasureProb (Run (workspaceBitOracle z) C ψ)
      (if f z then E else Eᶜ)) :
    Real.sqrt (blockSensitivity f : ℝ) / 6 ≤ (QueryCount C : ℝ) := by
  classical
  have hbs : blockSensitivity f ≤ 36 * QueryCount C ^ 2 := by
    unfold blockSensitivity
    refine Finset.sup_le fun k hk => ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
    unfold blockSensitivityAt
    refine Finset.sup_le fun blocks hblocks => ?_
    obtain ⟨hs, hd⟩ := (Finset.mem_filter.mp hblocks).2
    exact sensitive_blocks_card_le_query_count_sq f C ψ E hC hψ hsuccess x blocks hs hd
  have hr : (blockSensitivity f : ℝ) ≤ (6 * (QueryCount C : ℝ)) ^ 2 := by
    rw [mul_pow]
    norm_num
    exact_mod_cast hbs
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq (by positivity)] at hs
  linarith

end Qatlib.Papers.QQueryIntro25.MainResults
