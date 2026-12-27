/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.PhasedDiscard
public import Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.SparseSchedule

@[expose] public section

/-!
# Sparse Taylor simulation with a reversible row table

The equal-weight construction below Eq. (25) of [BerryEtAl2015Taylor] gives a
finite list of one-sparse terms. We use a row table of those terms, recording
the nonzero column and exact phase. Every compiled segment acts on a fresh
auxiliary register. All answers and all other auxiliary outputs are discarded.

The cost unit is one reversible lookup in the term table. A fixed matrix
instruction, including the phase operation, counts as one macro. The table
depends on the chosen decomposition. Access to positions and entries of
the original Hamiltonian is a different oracle model.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], arXiv:1412.4687v1, pp. 3–4.
-/

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.SparseHam05.MainResults (ColSparse OneSparse)
open Qatlib.Papers.TruncTaylor14.DiscardCore

namespace Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.PhasedSelect

variable {L N K : ℕ}

/-- Apply each compiled word to the preceding system output with fresh blank
registers, taking the complete auxiliary trace before the next segment. -/
def Rows.channel (R : Rows L N) (h : Fin L → ℝ) (j₀ : Fin L) (K : ℕ) :
    List ℝ → (Operator N →ₗ[ℂ] Operator N)
  | [] => LinearMap.id
  | u :: ts => (R.channel h j₀ K ts).comp (R.rowDiscardStep h j₀ K u)

/-- Compiling for the row table preserves the entire discarded channel, including
all outcomes, for every real list of durations and common cutoff. -/
theorem Rows.channel_eq (R : Rows L N) (h : Fin L → ℝ) (j₀ : Fin L) (K : ℕ) (ts : List ℝ) :
    R.channel h j₀ K ts = scheduledChannel h R.matrix j₀ K ts := by
  induction ts with
  | nil => rfl
  | cons u ts ih => rw [Rows.channel, ih, Rows.rowDiscardStep_eq, scheduledChannel]

/-- Total charges for a list of words. A single compiled row implementation is
used for every term access, including those in an adjoint body. -/
theorem Rows.list_cost (R : Rows L N) (K : ℕ)
    (ws : List (List (AdjointStep (Rows.DiscardInput L N K)))) :
    let cs := ws.map (R.compileDiscard K)
    (cs.map adjointQueryCount).sum = 2 * (ws.map adjointQueryCount).sum ∧
    (cs.map adjointGateCount).sum =
      (ws.map adjointGateCount).sum + 2 * (ws.map adjointQueryCount).sum ∧
    ((∀ w ∈ ws, WellFormedAdjointCircuit w) → ∀ w ∈ cs, WellFormedAdjointCircuit w) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨_, hq, hg, hw⟩ := R.compile_discard_correct K w
    dsimp only at ih ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, hq, hg, ih.1, ih.2.1]
    refine ⟨by omega, by omega, ?_⟩
    intro h v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hw (h _ List.mem_cons_self)
    · exact ih.2.2 (fun a ha => h a (List.mem_cons_of_mem _ ha)) v hv'

/-- Given a sparse Hermitian matrix, there exists an exact phase table on the
original system for which the row circuit reaches the requested tolerance.
For d²Mt/ε ≥ 1, the degree and segment count give the exact totals below.
The asymptotic estimate also requires τ = d²Mt ≥ 1 and sufficiently large τ/ε.
The constants are independent of the register dimension and of the table. -/
theorem sparse_row_simulation :
    ∃ C x₀ : ℝ, 0 < C ∧ 512 ≤ x₀ ∧
    ∀ {N d : ℕ} {H : Operator N} {M t ε : ℝ},
      H.IsHermitian → 0 < d → ColSparse d H → (∀ i j, ‖H i j‖ ≤ M) →
      0 < t → 0 < ε →
      let γ := ε / (4 * t)
      let τ := (d : ℝ) ^ 2 * M * t
      1 ≤ τ / ε →
      ∃ (L : ℕ) (R : Rows L N) (j₀ : Fin L),
        let h := fun _ : Fin L => γ
        let G := ∑ j, (γ : ℂ) • R.matrix j
        let T := t * (L * γ)
        let r := ⌈T / Real.log 2⌉₊
        let ts := segmentTimes (L * γ) t
        let K := discardOrder r (ε / 2)
        let ws := ts.map fun u => sourceTaylorDiscardWord (I := Fin N) h j₀ u K
        let cs := ws.map (R.compileDiscard K)
        let Φ := R.channel h j₀ K ts
        let U := HamiltonianEvolution H t
        let q := (cs.map adjointQueryCount).sum
        let g := (cs.map adjointGateCount).sum
        (∀ j, OneSparse (R.matrix j) ∧ (R.matrix j).IsHermitian ∧ R.matrix j * R.matrix j = 1) ∧
        G.IsHermitian ∧ ‖G - H‖ ≤ γ ∧ (L : ℝ) = 4 * T / ε ∧ T ≤ 8 * τ ∧
        ts.length = r ∧ ts.sum = t ∧ (∀ w ∈ cs, WellFormedAdjointCircuit w) ∧
        q = 6 * r * K ∧ g = r * (12 * K + 12) ∧
        CompletelyPositive Φ ∧ TracePreserving Φ ∧
        (∀ ρ : Operator N, ρ.PosSemidef → ρ.trace = 1 → (Φ ρ - U * ρ * Uᴴ).traceNorm ≤ ε) ∧
        finiteDiamondDistance Φ (conjBranch U) ≤ ENNReal.ofReal ε ∧
        (1 ≤ τ → x₀ ≤ τ / ε → ((q + g : ℕ) : ℝ) ≤
          C * τ * Real.log (τ / ε) / Real.log (Real.log (τ / ε))) := by
  obtain ⟨C, x₀, hC, hx₀, rate⟩ := sparse_discard_cost_rate
  refine ⟨2 * C, x₀, by positivity, hx₀, ?_⟩
  intro N d H M t ε hH hd hs hb ht he γ τ hx
  obtain ⟨L, V, j₀, hv, hG, hn, hl, hT, hlen, hsum, hw, hq, hg, hp, htr, herr, hf⟩ :=
    sparse_discard_simulation hH hd hs hb ht he hx
  obtain ⟨R, heq⟩ := rows_of_terms V (fun j => (hv j).1)
    (fun j => (hv j).2.1) (fun j => (hv j).2.2.1)
  subst V
  let T := t * (L * γ)
  let r := ⌈T / Real.log 2⌉₊
  let K := discardOrder r (ε / 2)
  let ts := segmentTimes (L * γ) t
  let h := fun _ : Fin L => γ
  let words := ts.map (fun u => sourceTaylorDiscardWord (I := Fin N) h j₀ u K)
  obtain ⟨cq, cg, cw⟩ := R.list_cost K words
  change (words.map adjointQueryCount).sum = 3 * r * K at hq
  change (words.map adjointGateCount).sum = r * (6 * K + 12) at hg
  rw [hq] at cq
  rw [hg, hq] at cg
  have hcw := cw hw
  refine ⟨L, R, j₀, fun j => ⟨(hv j).1, (hv j).2.1, (hv j).2.2.1⟩, hG, hn,
    hl, hT, hlen, hsum, hcw, cq.trans (by ring), cg.trans (by ring), ?_⟩
  rw [Rows.channel_eq]
  refine ⟨hp, htr, herr, hf, ?_⟩
  intro htau hwide
  have hr := rate τ ε T htau he hT hwide
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hr zero_le_two).trans_eq (by ring))
  let cs := words.map (R.compileDiscard K)
  change (((cs.map adjointQueryCount).sum + (cs.map adjointGateCount).sum : ℕ) : ℝ) ≤ _
  unfold cs
  rw [cq, cg]
  change ((2 * (3 * r * K) + (r * (6 * K + 12) + 2 * (3 * r * K)) : ℕ) : ℝ) ≤
    2 * ((3 * r * K + r * (6 * K + 12) : ℕ) : ℝ)
  push_cast
  nlinarith [show (0 : ℝ) ≤ r by positivity]

end Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.PhasedSelect
