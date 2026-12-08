/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SortDistinct01.MainResults.ThresholdStepBound
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Qatlib.Papers.SortDistinct01.MainResults.AdversaryMethod

/-!
# Ordered-search query lower bound

[HoyerNeerbekShi2001], Theorem 1, uses nonzero ordered words and the phase oracle
of Eq. (4). The active workspace is finite and the query acts as the identity on
an arbitrary orthogonal idle space, including registers with query address at least N.
The same unitary can mix both sectors after every query. A correct projective readout
of the resulting trajectory gives the harmonic lower bound.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.SortDistinct01.MainResults

open Qatlib.Papers.SortDistinct01.MainResults (sortedInput firstOne_sortedInput)

open Qatlib.Papers.SortDistinct01.MainResults.QueryDefs
open Qatlib.Papers.SortDistinct01.MainResults.AdversaryMethod
open scoped ComplexInnerProductSpace BigOperators

/-- The queried register together with an orthogonal sector on which all oracles agree. -/
abbrev SearchSpace (Z N : ℕ) (E : Type*) := WithLp 2 (QState Z N × E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Z N : ℕ}

/-- Eq. (4) applies the threshold phase to legal query addresses and leaves idle
addresses alone. -/
def searchOracle (k : Fin N) (u : SearchSpace Z N E) : SearchSpace Z N E :=
  WithLp.toLp 2 (phaseOracle (thresholdPhase k) u.fst, u.snd)

private theorem phase_norm (k : Fin N) (u : QState Z N) :
    ‖phaseOracle (thresholdPhase k) u‖ = ‖u‖ := by
  have hphase (i : Fin N) : ‖thresholdPhase k i‖ = 1 := by
    by_cases h : k ≤ i <;> simp [thresholdPhase,
      Qatlib.Papers.SortDistinct01.MainResults.OrderedSearch.signOf, sortedInput, h]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [phaseOracle, mkQ, hphase]

omit [InnerProductSpace ℂ E] in
/-- Every legal search oracle preserves the full state norm, including idle coordinates. -/
theorem search_oracle_norm (k : Fin N) (u : SearchSpace Z N E) :
    ‖searchOracle k u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [WithLp.prod_norm_sq_eq_of_L2, searchOracle, phase_norm]

/-- Independent idle components cancel from the before/after overlap difference. -/
theorem search_oracle_progress_le (hN : 2 ≤ N) (ψ : Fin N → SearchSpace Z N E)
    (hu : ∀ k, ‖ψ k‖ ≤ 1) (U : SearchSpace Z N E ≃ₗᵢ[ℂ] SearchSpace Z N E) :
    ‖thresholdPotential ψ - thresholdPotential (fun k => U (searchOracle k (ψ k)))‖ ≤
      Real.pi * N := by
  let active (k : Fin N) := (ψ k).fst
  have ha (k : Fin N) : ‖active k‖ ≤ 1 := (WithLp.norm_fst_le _ (ψ k)).trans (hu k)
  have h := threshold_query_progress_le hN active ha (LinearIsometryEquiv.refl ℂ _)
  change ‖thresholdPotential active - thresholdPotential (fun k => phaseOracle (thresholdPhase k) (active k))‖ ≤ _ at h
  have cancel (k l : Fin N) :
      ⟪ψ k, ψ l⟫ - ⟪U (searchOracle k (ψ k)), U (searchOracle l (ψ l))⟫ =
        ⟪active k, active l⟫ - ⟪phaseOracle (thresholdPhase k) (active k),
          phaseOracle (thresholdPhase l) (active l)⟫ := by
    rw [U.inner_map_map]
    change (_ + ⟪(ψ k).snd, (ψ l).snd⟫) - (_ + ⟪(ψ k).snd, (ψ l).snd⟫) = _
    abel
  convert h using 2
  simp only [thresholdPotential, ← Finset.sum_sub_distrib, ← mul_sub, cancel]

/-- The actual states after successive queries, starting with the common state
after the initial unitary in Eq. (5). -/
def searchRun (U : SearchSpace Z N E ≃ₗᵢ[ℂ] SearchSpace Z N E) (u : SearchSpace Z N E)
    (k : Fin N) : ℕ → SearchSpace Z N E
  | 0 => u
  | j + 1 => U (searchOracle k (searchRun U u k j))

private theorem run_norm (U : SearchSpace Z N E ≃ₗᵢ[ℂ] SearchSpace Z N E)
    (u : SearchSpace Z N E) (k : Fin N) (j : ℕ) : ‖searchRun U u k j‖ = ‖u‖ := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [searchRun, U.norm_map, search_oracle_norm] using ih

private theorem projection_mass (P : E →L[ℂ] E) (hi : ∀ x, P (P x) = P x)
    (hs : ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫) (v : E) :
    ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
  have ho : ⟪P v, v - P v⟫ = 0 := by
    rw [hs, map_sub, hi, sub_self, inner_zero_right]
  simpa only [add_sub_cancel, pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P v) (v - P v) ho

/-- Theorem 1 for genuine finite-workspace phase queries with an arbitrary idle sector.
Pairwise disjoint answer projectors accept their own final states with probability
at least 1−ε. Their other acceptance probabilities follow by orthogonality. -/
theorem ordered_algorithm_query_lower_bound {T : ℕ} (hN : 1 ≤ N)
    (U : SearchSpace Z N E ≃ₗᵢ[ℂ] SearchSpace Z N E) (u : SearchSpace Z N E) (hu : ‖u‖ = 1)
    (P : Fin N → SearchSpace Z N E →L[ℂ] SearchSpace Z N E)
    (hi : ∀ k x, P k (P k x) = P k x) (hs : ∀ k x y, ⟪P k x,y⟫ = ⟪x,P k y⟫)
    (hsep : ∀ k l, k ≠ l → ∀ v, P k (P l v) = 0)
    (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hok : ∀ k, 1 - ε ≤ ‖P k (searchRun U u k T)‖ ^ 2) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * (1 / Real.pi) * ((harmonic N : ℝ) - 1) ≤ T := by
  by_cases htwo : 2 ≤ N
  · let W (j : ℕ) := (thresholdPotential (fun k => searchRun U u k j)).re
    have hstart : W 0 = N * ((harmonic N : ℝ) - 1) := by
      change (thresholdPotential (fun _ : Fin N => u)).re = _
      rw [initial_threshold_potential N u hu, Complex.ofReal_re]
      ring
    have hwrong (k l : Fin N) (hd : k ≠ l) : ‖P k (searchRun U u l T)‖ ^ 2 ≤ ε := by
      let v := searchRun U u l T
      have h1 := projection_mass (P l) (hi l) (hs l) v
      have h2 := projection_mass (P k) (hi k) (hs k) (v - P l v)
      have hkl : P k (v - P l v) = P k v := by rw [map_sub, hsep k l hd, sub_zero]
      rw [hkl] at h2
      have hn : ‖v‖ = 1 := (run_norm U u l T).trans hu
      change ‖P k v‖ ^ 2 ≤ ε
      have hy : 1 - ε ≤ ‖P l v‖ ^ 2 := hok l
      nlinarith [sq_nonneg (‖v - P l v - P k v‖)]
    have hend := final_threshold_potential_le (fun k => searchRun U u k T)
      (fun k => (run_norm U u k T).trans hu) P hi hs ε hε he hok hwrong
    apply theorem1_ordered_search_lower_bound hN hε he hstart
    · intro j _
      have h := search_oracle_progress_le htwo (fun k => searchRun U u k j)
        (fun k => ((run_norm U u k j).trans hu).le) U
      exact (Complex.abs_re_le_norm (_ - _)).trans h
    · apply (Complex.re_le_norm _).trans
      rw [hstart]
      rw [W0_ordered_eq]
      exact hend.trans_eq (mul_comm _ _)
  · obtain rfl : N = 1 := by omega
    simp [harmonic]

/-- Exact readout requires strictly more than (log N − 1)/π queries. -/
theorem ordered_exact_query_lower_bound {T : ℕ} (hN : 1 ≤ N)
    (U : SearchSpace Z N E ≃ₗᵢ[ℂ] SearchSpace Z N E) (u : SearchSpace Z N E) (hu : ‖u‖ = 1)
    (P : Fin N → SearchSpace Z N E →L[ℂ] SearchSpace Z N E)
    (hi : ∀ k x, P k (P k x) = P k x) (hs : ∀ k x y, ⟪P k x,y⟫ = ⟪x,P k y⟫)
    (hsep : ∀ k l, k ≠ l → ∀ v, P k (P l v) = 0)
    (hok : ∀ k, 1 ≤ ‖P k (searchRun U u k T)‖ ^ 2) :
    (1 / Real.pi) * (Real.log N - 1) < T := by
  have h := ordered_algorithm_query_lower_bound hN U u hu P hi hs hsep 0
    (by norm_num) (by norm_num) (by simpa using hok)
  simp only [zero_mul, Real.sqrt_zero, mul_zero, sub_zero, one_mul] at h
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log (N : ℝ) < Real.log ((N+1 : ℕ) : ℝ) := by
    apply Real.strictMonoOn_log hpos (show 0 < ((N+1 : ℕ) : ℝ) by positivity)
    push_cast
    linarith
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right (hlog.trans_le (log_add_one_le_harmonic N)) 1)
    (by positivity : (0 : ℝ) < 1 / Real.pi)).trans_le h

end Qatlib.Papers.SortDistinct01.MainResults
