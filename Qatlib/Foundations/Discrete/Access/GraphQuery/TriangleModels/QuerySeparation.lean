/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Discrete.Access.GraphQuery.TriangleModels.CertificateFlows
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Comparing triangle query bounds

[TriangleFind12], Theorem 7 ([arXiv:1210.1014v1](https://arxiv.org/abs/1210.1014v1)) gives the
`n^(9/7)` detection upper rate using learning graphs. [TriangleFind14], Theorem 1.1
([arXiv:1407.0085v2](https://arxiv.org/abs/1407.0085v2)) gives an unweighted upper rate of
`n^(5/4)` up to polylogarithmic factors. The lower rate from [BelovsRosmanis2012], Proposition 13
([arXiv:1210.3279v2](https://arxiv.org/abs/1210.3279v2)) concerns
modular triangle sum and the nonadaptive triangle certificate structure. Its quantum
query consequence uses Theorem 5 with alphabet size at least twice the number of
triangle certificates.

The oracle restriction yields the three-target output and query budget rules. The asymptotic
comparison assumes the corresponding source bounds and uses constants uniform in vertex count.
It gives query-rate separation for the restricted models, with no time or gate-count estimate.
-/

open Filter Asymptotics
open scoped BigOperators Classical

namespace Qatlib.Foundations.GraphQuery.TriangleModels

/-- Return the first witness found among the three public target runs. -/
def combineTargets {T : Type*} (out : Fin 3 → Option T) : Option T :=
  (out 0).or ((out 1).or (out 2))

/-- Whenever all three exact-target outputs are correct, their first witness solves the
modular problem. This implication also applies pointwise to the joint success event of
bounded-error runs. -/
theorem combine_targets_correct {n q : ℕ} [NeZero q] (x : Edge n → ZMod q)
    (out : Fin 3 → Option (Triangle n))
    (h : ∀ k : Fin 3, CorrectOutput (ExactTriangle (fun e => some (residueWeights x e))
      ((k.val : ℤ) * q)) (out k)) : CorrectOutput (ModularTriangle x) (combineTargets out) := by
  have lift (k : Fin 3) : ∀ t, out k = some t → ModularTriangle x t := by
    intro t ht
    have hk := h k
    rw [ht] at hk
    exact (modular_triangle_iff_exact x t).mpr ⟨k, hk⟩
  unfold combineTargets
  cases h₀ : out 0 with
  | some t => exact lift 0 t h₀
  | none =>
    cases h₁ : out 1 with
    | some t => exact lift 1 t h₁
    | none =>
      cases h₂ : out 2 with
      | some t => exact lift 2 t h₂
      | none =>
        change ¬ ∃ t, ModularTriangle x t
        rintro ⟨t, ht⟩
        obtain ⟨k, hk⟩ := (modular_triangle_iff_exact x t).mp ht
        have hout : out k = none := by
          have hv : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hv with rfl | rfl | rfl
          exacts [h₀, h₁, h₂]
        have hnone := h k
        rw [hout] at hnone
        exact hnone ⟨t, hk⟩

/-- In a joint finite probability space, the modular failure count is at most the sum
of the three exact-target failure counts. The joint outcome may correlate the runs. -/
theorem combine_targets_failure_count {n q : ℕ} [NeZero q] {Ω : Type*} [Fintype Ω]
    (x : Edge n → ZMod q) (out : Ω → Fin 3 → Option (Triangle n)) :
    (Finset.univ.filter fun r => ¬ CorrectOutput (ModularTriangle x) (combineTargets (out r))).card ≤
      ∑ k : Fin 3, (Finset.univ.filter fun r => ¬ CorrectOutput
        (ExactTriangle (fun e => some (residueWeights x e)) ((k.val : ℤ) * q)) (out r k)).card := by
  classical
  let failures (k : Fin 3) : Finset Ω := Finset.univ.filter fun r => ¬ CorrectOutput
    (ExactTriangle (fun e => some (residueWeights x e)) ((k.val : ℤ) * q)) (out r k)
  change _ ≤ ∑ k, (failures k).card
  refine (Finset.card_le_card (t := Finset.univ.biUnion failures) ?_).trans Finset.card_biUnion_le
  intro r hr
  have hbad := (Finset.mem_filter.mp hr).2
  have hex : ∃ k, r ∈ failures k := by
    by_contra! h
    exact hbad (combine_targets_correct x (out r) (fun k => by simpa [failures] using h k))
  exact Finset.mem_biUnion.mpr (hex.imp fun _ hk => ⟨Finset.mem_univ _, hk⟩)

/-- A uniform bound on the three target runs bounds the number of modular oracle calls by
three times that budget when the exact-target routines use the residue response register.
For a different response encoding, count both modular calls of compute–uncompute in each
target run's cost. Choosing the public target uses no oracle calls. -/
theorem target_query_budget (cost : Fin 3 → ℕ) (budget : ℕ) (h : ∀ k, cost k ≤ budget) :
    (∑ k, cost k) ≤ 3 * budget := by
  calc
    (∑ k, cost k) ≤ ∑ _k : Fin 3, budget := Finset.sum_le_sum fun k _ => h k
    _ = 3 * budget := by simp

/-- The power-law rate in the earlier triangle learning-graph upper bound. -/
noncomputable def learningGraphUpperRate (n : ℕ) : ℝ := (n : ℝ) ^ (9 / 7 : ℝ)

/-- The weighted and nonadaptive-learning-graph lower rate at vertex count `n`. -/
noncomputable def restrictedLowerRate (n : ℕ) : ℝ :=
  learningGraphUpperRate n / Real.sqrt (Real.log (n : ℝ))

/-- The unweighted quantum query upper rate with a fixed logarithmic exponent. -/
noncomputable def unweightedUpperRate (k n : ℕ) : ℝ :=
  (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (n : ℝ) ^ k

/-- Above one vertex, the earlier power-law upper rate differs from the restricted
lower rate by the square root of a logarithm. -/
theorem restricted_rate_mul_sqrt_log {n : ℕ} (hn : 1 < n) :
    restrictedLowerRate n * Real.sqrt (Real.log (n : ℝ)) = learningGraphUpperRate n := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (Real.log_pos hnR)).ne'

/-- Every fixed polylogarithmic factor is dominated by the polynomial gap between the
unweighted upper rate and the restricted lower rate. -/
theorem unweighted_rate_isLittleO (k : ℕ) :
    unweightedUpperRate k =o[atTop] restrictedLowerRate := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := (1 / 28 : ℝ))
    ((k : ℝ) + 1 / 2) (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact_mod_cast (by omega : 1 < n)
  have hscale := h.mul_isBigO
    (isBigO_refl (fun n : ℕ => (n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt (Real.log (n : ℝ))) atTop)
  apply hscale.congr'
  · filter_upwards [hpos] with n hn
    dsimp [unweightedUpperRate, Function.comp_def]
    have hl := Real.log_pos hn
    rw [Real.rpow_add hl, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.2 hl).ne']
  · filter_upwards [hpos] with n hn
    dsimp [restrictedLowerRate, learningGraphUpperRate, Function.comp_def]
    rw [← mul_div_assoc, ← Real.rpow_add (lt_trans zero_lt_one hn)]
    norm_num

/-- A uniform lower bound transfers through any uniformly bounded query simulation. In the
three-target reduction the simulation factor is three once the target budgets are measured
at the required error level. For certificate flows a separate compiler supplies the factor. -/
theorem restricted_lower_of_simulation {source target : ℕ → ℝ} {c factor : ℝ}
    (hc : 0 < c) (hf : 0 < factor)
    (lower : ∀ᶠ n in atTop, c * restrictedLowerRate n ≤ source n)
    (simulation : ∀ᶠ n in atTop, source n ≤ factor * target n) :
    0 < c / factor ∧ ∀ᶠ n in atTop, (c / factor) * restrictedLowerRate n ≤ target n := by
  refine ⟨div_pos hc hf, ?_⟩
  filter_upwards [lower, simulation] with n hn hs
  rw [div_mul_eq_mul_div₀, div_le_iff₀ hf, mul_comm (target n)]
  exact hn.trans hs

/-- A valid unweighted query upper bound is eventually strictly smaller than each supplied
weighted and certificate-flow lower bound, with all constants independent of the input size. -/
theorem eventually_unweighted_cost_lt {u w l : ℕ → ℝ} {C cW cL : ℝ} {k : ℕ}
    (hC : 0 < C) (hW : 0 < cW) (hL : 0 < cL)
    (upper : ∀ᶠ n in atTop, u n ≤ C * unweightedUpperRate k n)
    (weighted : ∀ᶠ n in atTop, cW * restrictedLowerRate n ≤ w n)
    (learning : ∀ᶠ n in atTop, cL * restrictedLowerRate n ≤ l n) :
    ∀ᶠ n in atTop, u n < w n ∧ u n < l n := by
  let c := min cW cL
  have hc : 0 < c := lt_min hW hL
  have hsmall := (unweighted_rate_isLittleO k).bound (show 0 < c / (2 * C) by positivity)
  filter_upwards [upper, weighted, learning, hsmall, eventually_ge_atTop (2 : ℕ)]
    with n hu hw hl hs hn
  have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hp : 0 < restrictedLowerRate n := by
    unfold restrictedLowerRate learningGraphUpperRate
    exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hnR) _) (Real.sqrt_pos.2 (Real.log_pos hnR))
  have hnn : 0 ≤ unweightedUpperRate k n := by
    unfold unweightedUpperRate
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg (Real.log_pos hnR).le _)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hp.le] at hs
  have hlt : u n < c * restrictedLowerRate n := calc
    u n ≤ C * unweightedUpperRate k n := hu
    _ ≤ C * (c / (2 * C) * restrictedLowerRate n) := mul_le_mul_of_nonneg_left hs hC.le
    _ = c * restrictedLowerRate n / 2 := by field_simp [hC.ne']
    _ < c * restrictedLowerRate n := by linarith [mul_pos hc hp]
  exact ⟨hlt.trans_le ((mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans hw),
    hlt.trans_le ((mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans hl)⟩

/-- Suppose the modular problem has the restricted lower rate at the chosen success
threshold. An exact-target budget that pays for the three-run simulation at that threshold
and a certificate-flow family with a uniform modular compiler both cost eventually more
than the supplied unweighted query upper bound. -/
theorem separation_of_modular_lower {u modular exactBudget : ℕ → ℝ}
    (g : ∀ n, CertificateFlow n) {C c K : ℝ} {k : ℕ}
    (hC : 0 < C) (hc : 0 < c) (hK : 0 < K)
    (upper : ∀ᶠ n in atTop, u n ≤ C * unweightedUpperRate k n)
    (lower : ∀ᶠ n in atTop, c * restrictedLowerRate n ≤ modular n)
    (exactSimulation : ∀ᶠ n in atTop, modular n ≤ 3 * exactBudget n)
    (flowCompilation : ∀ᶠ n in atTop, modular n ≤ K * (g n).cost) :
    ∀ᶠ n in atTop, u n < exactBudget n ∧ u n < (g n).cost := by
  obtain ⟨hW, hw⟩ := restricted_lower_of_simulation hc (by norm_num) lower exactSimulation
  obtain ⟨hL, hl⟩ := restricted_lower_of_simulation hc hK lower flowCompilation
  exact eventually_unweighted_cost_lt hC hW hL upper hw hl

end Qatlib.Foundations.GraphQuery.TriangleModels
