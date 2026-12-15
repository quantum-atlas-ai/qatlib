/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Flows.HypergraphCuts.Hyperedges
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Hypergraph spectral-to-cut transfer

The spectral and cut success conditions of [LiuEtAl25], Definitions 2.4–2.5 and
Corollary 5.1, quantify over all potentials or all shores of the same output.
Consequently the probability of spectral success is a lower bound for the
probability of simultaneous cut success. The leverage-score construction and
chaining bound of the [locked version](https://arxiv.org/pdf/2505.01763v1) are
separate inputs. The two time terms in Theorem 4.1 are compared explicitly.
-/

open scoped BigOperators Classical
open Qatlib.Foundations.HypergraphCuts.Hyperedges

namespace Qatlib.Papers.HyperSpar25.CutTransfer

variable {V E : Type*} [Fintype E]

/-- Keep the input's indexed hyperedges and replace their weights. Zero weights omit an edge. -/
def reweight (H : Hypergraph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) : Hypergraph V E :=
  ⟨H.vertices, w, hw⟩

/-- A single sampled output preserves every real potential up to relative error. -/
def SpectralSuccess (H H' : Hypergraph V E) (ε : ℝ) : Prop :=
  ∀ x, |H.energy x - H'.energy x| ≤ ε * H.energy x

/-- A single sampled output approximates all original cuts simultaneously. -/
def CutSuccess (H H' : Hypergraph V E) (ε : ℝ) : Prop :=
  ∀ shore, |H.cutWeight shore - H'.cutWeight shore| ≤ ε * H.cutWeight shore

/-- The mathematical reduction in Corollary 5.1 of [LiuEtAl25] holds on every successful draw. -/
theorem cut_success_of_spectral (H H' : Hypergraph V E) {ε : ℝ}
    (hs : SpectralSuccess H H' ε) : CutSuccess H H' ε := by
  intro shore
  simpa only [Hypergraph.energy_indicator] using hs (indicator shore)

/-- Mass of an event under a finite distribution supplied by the sampler. -/
noncomputable def eventMass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (event : Ω → Prop) : ℝ :=
  ∑ ω, if event ω then p ω else 0

/-- All cuts succeed on at least the mass of spectral success, with no union bound over shores. -/
theorem spectral_mass_le_cut_mass {Ω : Type*} [Fintype Ω] (H : Hypergraph V E)
    (sample : Ω → Hypergraph V E) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (ε : ℝ) :
    eventMass p (fun ω => SpectralSuccess H (sample ω) ε) ≤
      eventMass p (fun ω => CutSuccess H (sample ω) ε) := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : SpectralSuccess H (sample ω) ε
  · simp [h, cut_success_of_spectral H (sample ω) h]
  · by_cases hc : CutSuccess H (sample ω) ε <;> simp [h, hc, hp ω]

/-- Splitting each hyperedge's weight among its vertex pairs gives an underlying graph
energy bounded by the hypergraph energy, as used in Proposition C.2 of [LiuEtAl25]. -/
theorem pair_energy_le_hypergraph_energy (H : Hypergraph V E)
    (pairWeight : E → V × V → ℝ)
    (hnonneg : ∀ e uv, 0 ≤ pairWeight e uv)
    (hsum : ∀ e, ∑ uv ∈ (H.vertices e ×ˢ H.vertices e), pairWeight e uv = H.weight e)
    (x : V → ℝ) :
    ∑ e, ∑ uv ∈ (H.vertices e ×ˢ H.vertices e), pairWeight e uv * (x uv.1 - x uv.2) ^ 2 ≤
      H.energy x := by
  unfold Hypergraph.energy
  apply Finset.sum_le_sum
  intro e _
  rw [← hsum e, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro uv huv
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  exact mul_le_mul_of_nonneg_left (pair_sq_le_edgeEnergy _ _ hu hv) (hnonneg e uv)

/-- The setup term in Theorem 4.1 is bounded by the sampling term precisely when
the positive precision satisfies `ε ^ 2 * rank ≤ 1`. -/
theorem setup_le_sampling_iff (m n rank ε : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < rank) (hε : 0 < ε) :
    rank * Real.sqrt (m * n * rank) ≤ rank * (Real.sqrt (m * n) / ε) ↔ ε ^ 2 * rank ≤ 1 := by
  rw [mul_le_mul_iff_of_pos_left hr, le_div_iff₀ hε]
  rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hε.le) (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hm.le hn.le) hr.le),
    Real.sq_sqrt (mul_nonneg hm.le hn.le)]
  have hfactor : (m * n * rank) * ε ^ 2 = (m * n) * (ε ^ 2 * rank) := by ring
  rw [hfactor]
  simpa only [mul_one] using (mul_le_mul_iff_of_pos_left (mul_pos hm hn) :
    (m * n) * (ε ^ 2 * rank) ≤ (m * n) * 1 ↔ ε ^ 2 * rank ≤ 1)

/-- At rank 100 and precision one half, the two density conditions of [LiuEtAl25],
Remark 4.2, are satisfied at `m = nr`, while the setup term is five times
the sampling term. The corrected comparison is `setup_le_sampling_iff`. -/
theorem dense_rank_hundred_counterexample :
    let n : ℝ := 100
    let rank : ℝ := 100
    let m : ℝ := n * rank
    let ε : ℝ := 1 / 2
    Real.sqrt (n / m) ≤ ε ∧ n * rank ≤ m ∧
      rank * Real.sqrt (m * n * rank) = 5 * (rank * (Real.sqrt (m * n) / ε)) ∧
      rank * (Real.sqrt (m * n) / ε) < rank * Real.sqrt (m * n * rank) := by
  dsimp only
  have hsample : Real.sqrt ((100 : ℝ) * 100 * 100) = 1000 := by
    rw [show ((100 : ℝ) * 100 * 100) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsetup : Real.sqrt ((100 : ℝ) * 100 * 100 * 100) = 10000 := by
    rw [show ((100 : ℝ) * 100 * 100 * 100) = 10000 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩, le_rfl, ?_⟩
  rw [hsample, hsetup]
  norm_num

end Qatlib.Papers.HyperSpar25.CutTransfer
