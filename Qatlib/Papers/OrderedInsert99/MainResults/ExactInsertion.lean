/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.ExactLaurentProgramIffSDPTransport
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.TiPolynomialActualAlgorithmTransport
public import Qatlib.Papers.OrderedInsert99.MainResults.IteratedInsertion

@[expose] public section

/-!
# Exact Laurent certificates and ordered-insertion refinement

In [FarhiEtAl1999], Section 4, the alternating-root constraint is equality
of the absolute values of consecutive polynomial evaluations. The real
Laurent certificate produces a polynomial sequence satisfying that constraint
and a unitary circuit with exact folded readout. The block refinement from
Section 1 composes an exact base insertion procedure across levels.
-/

namespace Qatlib.Papers.OrderedInsert99.MainResults

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery

/-- The real Laurent certificate and the normalized coefficient formulation of the source
polynomial condition are equivalent at zero error. -/
theorem laurent_iff_exact_polynomial (n k : ℕ) [NeZero n] :
    exactTIProgram n k ↔ tiPolyConditions n k 0 :=
  ⟨exactLaurentProgram_to_polyConditions n k,
    fun h => (exactLaurentProgramIffSDP n k).mpr (tiPolyConditions_implies_tiSDPFeasible n k 0 h)⟩

/-- A Laurent certificate gives a normalized polynomial word, counted with its initial
preparation gate, that returns the correct folded output on every translation of the oracle. -/
theorem laurent_exact_insertion (n k : ℕ) [NeZero n] (h : exactTIProgram n k) :
    ∃ p : ℕ → Fin n → ℂ,
      IsUnitaryCircuit (tiPolynomialPreparedWord n k p) ∧
      QueryCount (tiPolynomialPreparedWord n k p) = k ∧
      GateCount (tiPolynomialPreparedWord n k p) = k + 1 ∧
      ∀ j : Fin (2*n),
        MeasureProb (Run (PhaseOracle (ospBit n j)) (tiPolynomialPreparedWord n k p) (Ket 0))
          (tiFoldedEvent n (ospFun n j)) = 1 := by
  classical
  obtain ⟨p, hinit, hnorm, hnorm₀, hlast, hmatch⟩ := exactLaurentProgram_to_polyConditions n k h
  have hall : ∀ t ∈ Finset.Icc 0 k, ∑ i, Complex.normSq (p t i) = 1 := by
    intro t ht
    by_cases ht₀ : t = 0
    · simpa only [ht₀] using hnorm₀
    · exact hnorm t (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp ht).2⟩)
  have heq : Complex.normSq (p k 0) = 1 := by
    apply le_antisymm
    · rw [← hall k (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)]
      exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (p k i)) (Finset.mem_univ _)
    · simpa using hlast
  obtain ⟨_, hunit, _, _, hqueries, hgates, _, _, _, _, hrun⟩ :=
    tiPolynomialActualAlgorithm n k p hinit hall hmatch
  exact ⟨p, hunit, hqueries, hgates, fun j => (hrun j).2.2.2.2.2.2.trans heq⟩

/-- A threshold oracle indexed by the last element of each block. -/
def blockOracle (oracle : ℕ → Bool) (lo width : ℕ) (i : ℕ) : Bool :=
  oracle (lo + i * width + (width - 1))

/-- The comparison at the end of a block tests the quotient of the insertion position. -/
theorem blockOracle_threshold (target lo width i : ℕ) (hw : 0 < width) :
    blockOracle (fun j => decide (j < lo + target)) lo width i =
      decide (i < target / width) := by
  unfold blockOracle
  rw [decide_eq_decide]
  rw [show lo + i * width + (width - 1) = lo + (i * width + (width - 1)) by omega,
    Nat.add_lt_add_iff_left, Nat.lt_div_iff_mul_lt hw]
  omega

/-- An insertion procedure returns a position and its query count. Each refinement now goes
to the selected block and keeps the accumulated count. -/
def refineInsertion (m : ℕ) (base : (ℕ → Bool) → ℕ × ℕ)
    (oracle : ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, lo => (lo, 0)
  | h+1, lo =>
    let width := m ^ h
    let top := base (blockOracle oracle lo width)
    let rest := refineInsertion m base oracle h (lo + top.1 * width)
    (rest.1, top.2 + rest.2)

/-- With an exact size-`m` base procedure, the refinement returns the right insertion slot
among `m^h` slots. Its total is bounded by `h*k` when each base run uses at most `k` queries. -/
theorem refineInsertion_correct (m k : ℕ) (hm : 0 < m) (base : (ℕ → Bool) → ℕ × ℕ)
    (hbase : ∀ (j : ℕ), j < m → base (fun i => decide (i < j)) = (j, k))
    (h lo target : ℕ) (ht : target < m ^ h) :
    refineInsertion m base (fun i => decide (i < lo + target)) h lo =
      (lo + target, h * k) := by
  induction h generalizing lo target with
  | zero =>
      have ht₀ : target = 0 := by simpa using ht
      simp [refineInsertion, ht₀]
  | succ h ih =>
      let B := m ^ h
      have hB : 0 < B := pow_pos hm _
      have hj : target / B < m := (Nat.div_lt_iff_lt_mul hB).mpr (by
        simpa only [B, pow_succ'] using ht)
      have horacle : blockOracle (fun i => decide (i < lo + target)) lo B =
          fun i => decide (i < target / B) := by
        funext i
        exact blockOracle_threshold target lo B i hB
      change (let top := base (blockOracle (fun i => decide (i < lo + target)) lo B)
              let rest := refineInsertion m base (fun i => decide (i < lo + target)) h
                (lo + top.1 * B)
              (rest.1, top.2 + rest.2)) = _
      rw [horacle, hbase _ hj]
      have hd : lo + target / B * B + target % B = lo + target := by
        have := Nat.mod_add_div target B
        rw [Nat.mul_comm] at this
        omega
      have hrec := ih (lo + target / B * B) (target % B) (Nat.mod_lt _ hB)
      rw [hd] at hrec
      simp only [hrec, Nat.succ_mul, Nat.add_comm]



/-- An exact size-52 base procedure gives the source query rate at every refinement depth. -/
theorem refineInsertion_rate52 (base : (ℕ → Bool) → ℕ × ℕ)
    (hbase : ∀ j < 52, base (fun i => decide (i < j)) = (j, 3))
    (h target : ℕ) (ht : target < 52 ^ h) :
    let run := refineInsertion 52 base (fun i => decide (i < target)) h 0
    run.1 = target ∧
      (run.2 : ℝ) = (3 / Real.logb 2 52) * Real.logb 2 ((52 : ℝ) ^ h) := by
  have hr := refineInsertion_correct 52 3 (by decide) base hbase h 0 target ht
  dsimp only
  simp only [Nat.zero_add] at hr
  rw [hr]
  exact ⟨rfl, by simpa only [Nat.mul_comm] using
    Qatlib.Papers.OrderedInsert99.MainResults.query_growth_52 h⟩

/-- For two positions the source two-query Laurent certificate is explicit: after the first
query the Laurent polynomial is already constant. -/
theorem two_position_certificate : exactTIProgram 2 2 := by
  let q : ℕ → Fin 2 → ℝ := fun t i => if t = 0 then fejerCoeffs 2 i else
    if i = 0 then 1 else 0
  have h0 (z : ℂ) : laurentEval (q 0) z = 1 + (z + z⁻¹) / 2 := by
    norm_num [q, laurentEval, fejerCoeffs, Fin.sum_univ_two]
    ring
  have h1 (t : ℕ) (ht : t ≠ 0) (z : ℂ) : laurentEval (q t) z = 1 := by
    norm_num [q, laurentEval, ht, Fin.sum_univ_two]
  refine ⟨q, rfl, ⟨by simp [q], fun j hj => by simp [q, ne_of_gt hj]⟩,
    fun t _ => ?_, fun t ht z hz => ?_, fun t _ z hz => ?_⟩
  · by_cases ht : t = 0 <;> norm_num [q, fejerCoeffs, ht]
  · obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
    interval_cases t
    · rw [h1 1 (by decide), show 1 - 1 = 0 by decide, h0]
      have hzn : z ≠ 0 := by intro hz0; simp [hz0] at hz
      have hneg : z⁻¹ = -z := by
        apply inv_eq_of_mul_eq_one_left
        linear_combination -hz
      simp [hneg]
    · rw [h1 2 (by decide), h1 (2 - 1) (by decide)]
  · by_cases ht : t = 0
    · rw [ht, h0]
      have hi : z⁻¹ = star z := by
        have hz' : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
        simp [Complex.inv_def, hz']
      rw [hi]
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.star_def,
        Complex.conj_re]
      have hb := Complex.abs_re_le_norm z
      rw [hz] at hb
      linarith [(abs_le.mp hb).1]
    · simp [h1 t ht]

end Qatlib.Papers.OrderedInsert99.MainResults
