/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.MainTheorem
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.SieveAlgorithm.Algorithm1
import Mathlib.Tactic.Finiteness

@[expose] public section

/-!
# Full slope recovery over a power-of-two modulus

The descent in [Kuperberg2005], Algorithm 1, Step 4, uses the actual sieve output on each
restricted oracle. Retrying a failed readout uses fresh records, and the decoded parity
determines the restriction. Small moduli can be handled by a finite collision scan. The
query bound charges the original oracle through every restriction. It counts queries,
without charging Fourier synthesis or the classical cost of scheduling the sieve.
-/

open scoped ENNReal
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.HspRecovery.SieveAlgorithm

namespace Qatlib.Papers.DihHSPSieve03.SourceReduction

/-- The parity of the canonical representative of a slope. -/
def slopeParity {N : ℕ} (s : ZMod N) : Bool := decide (s.val % 2 = 1)

/-- Scan all reflected partners of the identity-tagged rotation, retaining the parity of the
one with equal oracle value. The reference value needs only one query. -/
noncomputable def scanParity {S : Type} [DecidableEq S] (n : ℕ)
    (f : DihedralReg (2 ^ n) → S) : Bool :=
  decide (∃ x : ZMod (2 ^ n), f (0, false) = f (x, true) ∧ slopeParity x = true)

/-- The scan returns exactly the hidden slope's parity. -/
theorem scan_parity_correct {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (n : ℕ)
    (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n))
    (hf : DihedralReflectionHides (2 ^ n) f s) : scanParity n f = slopeParity s := by
  have hc (x : ZMod (2 ^ n)) : f (0, false) = f (x, true) ↔ x = s := by
    rw [hf]
    simp [dihedralReflect]
  simp [scanParity, hc]

/-- One parity readout uses a collision scan at bounded register widths and the actual
oracle-driven sieve at larger widths. -/
noncomputable def parityPass {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (n : ℕ)
    (f : DihedralReg (2 ^ n) → S) : PMF (Option Bool) :=
  if n ≤ 1024 then PMF.pure (some (scanParity n f))
  else dihedralSieveActual n (Nat.ceil (Real.sqrt (n - 1))) f

/-- Try the parity pass at most `r` times, continuing only after a failed readout. -/
noncomputable def retryParity (pass : PMF (Option Bool)) : ℕ → PMF (Option Bool)
  | 0 => PMF.pure none
  | r + 1 => pass.bind fun
      | none => retryParity pass r
      | some b => PMF.pure (some b)

/-- Recover an entire slope, stopping on a failed parity level. Each successful parity
selects an embedding into the parent register, so every query ultimately calls the given
original oracle. -/
noncomputable def slopeRecovery {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (r : ℕ) : (n : ℕ) → (DihedralReg (2 ^ n) → S) → PMF (Option (ZMod (2 ^ n)))
  | 0, _ => PMF.pure (some 0)
  | n + 1, f => (retryParity (parityPass (n + 1) f) r).bind fun
      | none => PMF.pure none
      | some b => (slopeRecovery r n (parityRestrictedOracle n f b)).map
          (Option.map (parityLift n b))

/-- When a readout can report only one parity or failure, its bind has two contributing
branches. -/
private theorem parity_bind_apply {α : Type} (p : PMF (Option Bool)) (b : Bool)
    (hb : p (some (!b)) = 0) (k : Option Bool → PMF α) (x : α) :
    p.bind k x = p none * k none x + p (some b) * k (some b) x := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
  cases b <;> simp_all

/-- For a zero-error pass, retries leave the incorrect mass zero and raise the failure mass
to the number of attempts. -/
theorem retry_parity_law (p : PMF (Option Bool)) (b : Bool) (hb : p (some (!b)) = 0)
    (r : ℕ) : retryParity p r (some (!b)) = 0 ∧ retryParity p r none = p none ^ r := by
  induction r with
  | zero => simp [retryParity, PMF.pure_apply]
  | succ r ih =>
    constructor
    · rw [retryParity, parity_bind_apply p b hb]
      rw [show retryParity p r (some (!b)) = 0 from ih.1]
      cases b <;> simp [PMF.pure_apply]
    · rw [retryParity, parity_bind_apply p b hb]
      simp [ih.2, PMF.pure_apply, pow_succ, mul_comm]

/-- The large-window exponential scale dominates twice the window size. -/
private theorem sieve_exp_scale (m : ℕ) (hm : 30 ≤ m) :
    2 * (m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 3 - 2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m ≤ 32
    · have hl : (8 : ℝ) ≤ (m : ℝ) / 3 - 2 := by
        have hc : (30 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hu : (m : ℝ) ≤ 32 := by exact_mod_cast hs
      calc
        _ ≤ (2 : ℝ) ^ (8 : ℝ) := by rw [Real.rpow_ofNat]; norm_num; linarith
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hl
    · have ha : m - 3 < m := by omega
      have hb : 30 ≤ m - 3 := by omega
      have hcast : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := by
        exact Nat.cast_sub (by omega : 3 ≤ m)
      have he : (m : ℝ) / 3 - 2 = ((m - 3 : ℕ) : ℝ) / 3 - 2 + 1 := by rw [hcast]; ring
      have hmul := mul_le_mul_of_nonneg_right (ih (m - 3) ha hb) (show (0 : ℝ) ≤ 2 by norm_num)
      have hm33 : (33 : ℝ) ≤ m := by exact_mod_cast (show 33 ≤ m by omega)
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      calc
        _ ≤ 2 * ((m - 3 : ℕ) : ℝ) * 2 := by rw [hcast]; linarith
        _ ≤ _ := hmul

/-- The explicit parity estimate is at least one quarter for a window of size at least 30. -/
private theorem sieve_estimate_quarter (m : ℕ) (hm : 30 ≤ m) :
    (1 / 4 : ℝ) ≤ (1 - Real.exp (-(2 : ℝ) ^ ((m : ℝ) / 3 - 2))) ^ m -
      (2 : ℝ) ^ (-((2 ^ m : ℕ) : ℝ)) := by
  let x : ℝ := (2 : ℝ) ^ ((m : ℝ) / 3 - 2)
  have hscale : 2 * (m : ℝ) ≤ x := sieve_exp_scale m hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ x := by positivity
  have he := Real.add_one_le_exp x
  have hexp : (m : ℝ) * Real.exp (-x) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    linarith
  have hsmall : Real.exp (-x) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ -Real.exp (-x) by linarith) m
  have hpow' : (1 / 2 : ℝ) ≤ (1 - Real.exp (-x)) ^ m := by
    simp only [← sub_eq_add_neg, mul_neg] at hpow
    linarith
  have htwo : 2 ≤ (2 ^ m : ℕ) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ m by omega)
  have hs : -((2 ^ m : ℕ) : ℝ) ≤ -(2 : ℝ) := neg_le_neg (Nat.cast_le.mpr htwo)
  have htail := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hs
  have heq : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_ofNat]
    norm_num
  rw [heq] at htail
  exact (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2 - 1 / 4).trans (sub_le_sub hpow' htail)

/-- The actual parity pass never outputs a wrong bit and has failure mass at most three
quarters, uniformly over all widths. -/
theorem parity_pass_law {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (n : ℕ)
    (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n))
    (hf : DihedralReflectionHides (2 ^ n) f s) :
    parityPass n f (some (!slopeParity s)) = 0 ∧
      parityPass n f none ≤ (3 / 4 : ℝ≥0∞) := by
  classical
  by_cases hsmall : n ≤ 1024
  · simp [parityPass, hsmall, scan_parity_correct n f s hf, PMF.pure_apply]
  · let m := Nat.ceil (Real.sqrt (n - 1))
    have hn : 2 ≤ n := by omega
    have hz : (1024 : ℝ) ≤ (n : ℝ) - 1 := by
      have hc : (1025 : ℝ) ≤ n := by exact_mod_cast (show 1025 ≤ n by omega)
      linarith
    have hm : 30 ≤ m := by
      have hs : (30 : ℝ) ≤ Real.sqrt (n - 1) :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
      exact Nat.cast_le.mp (hs.trans (Nat.le_ceil _))
    let p := dihedralSieveActual n m f
    have hp : parityPass n f = p := by simp [parityPass, hsmall, p, m]
    have hbridge : p = (dihedralSieveRun n m s).1 :=
      Algorithm1.algorithm1_sieve_bridge n m S f s hf
    obtain ⟨hwrong, hcorrect, _⟩ := dihedralSieveAlgorithm n hn S f s hf
    have hb : p (some (!slopeParity s)) = 0 := by
      rw [hbridge]
      exact hwrong _ (by simp [slopeParity])
    have hc : (1 / 4 : ℝ≥0∞) ≤ p (some (slopeParity s)) := by
      rw [hbridge]
      have hq := ENNReal.ofReal_le_ofReal (sieve_estimate_quarter m hm)
      have hquarter : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
        norm_num
      rw [← hquarter]
      exact hq.trans hcorrect
    have ht := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_option, Fintype.sum_bool] at ht
    have hm' : p none + p (some (slopeParity s)) = 1 := by
      cases hbit : slopeParity s <;> simp_all [add_comm]
    refine ⟨hp ▸ hb, ?_⟩
    rw [hp]
    have ha : p none + (1 / 4 : ℝ≥0∞) ≤ (3 / 4 : ℝ≥0∞) + 1 / 4 := by
      calc
        _ ≤ p none + p (some (slopeParity s)) := add_le_add_right hc _
        _ = _ := hm'.trans (by
          rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
          exact (ENNReal.div_self (by norm_num) (by norm_num)).symm)
    exact (ENNReal.add_le_add_iff_right (by norm_num : (1 / 4 : ℝ≥0∞) ≠ ∞)).mp ha

/-- The full run has zero mass at every incorrect slope and failure at most the sum
of its per-level retry bounds. -/
theorem slope_recovery_law {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (r n : ℕ) (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n))
    (hf : DihedralReflectionHides (2 ^ n) f s) :
    (∀ u ≠ s, slopeRecovery r n f (some u) = 0) ∧
      slopeRecovery r n f none ≤ (n : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ r := by
  induction n with
  | zero =>
    constructor
    · intro u hu
      exfalso
      apply hu
      apply ZMod.val_injective
      have hu' := ZMod.val_lt u
      have hs' := ZMod.val_lt s
      simp only [pow_zero] at hu' hs'
      omega
    · simp [slopeRecovery, PMF.pure_apply]
  | succ n ih =>
    classical
    let b := slopeParity s
    obtain ⟨t, ht, _⟩ := parityLift_unique n s
    change parityLift n b t = s at ht
    have hf' : DihedralReflectionHides (2 ^ n) (parityRestrictedOracle n f b) t :=
      parityRestriction_hides n f b t (ht.symm ▸ hf)
    let p := retryParity (parityPass (n + 1) f) r
    let q := slopeRecovery r n (parityRestrictedOracle n f b)
    obtain ⟨hwrong, hfail⟩ := parity_pass_law (n + 1) f s hf
    obtain ⟨hp0, hp1⟩ := retry_parity_law (parityPass (n + 1) f) b hwrong r
    obtain ⟨hq0, hq1⟩ := ih (parityRestrictedOracle n f b) t hf'
    have hp : p none ≤ (3 / 4 : ℝ≥0∞) ^ r :=
      hp1.trans_le (pow_le_pow_left' hfail r)
    have hrun (x : Option (ZMod (2 ^ (n + 1)))) :
        slopeRecovery r (n + 1) f x =
          p none * PMF.pure none x + p (some b) * (q.map (Option.map (parityLift n b))) x := by
      unfold slopeRecovery
      exact parity_bind_apply p b hp0 _ x
    constructor
    · intro u hu
      rw [hrun]
      simp only [PMF.pure_apply, Option.some_ne_none, ite_false, mul_zero, zero_add]
      suffices (q.map (Option.map (parityLift n b))) (some u) = 0 by rw [this, mul_zero]
      rw [PMF.map_apply, tsum_fintype]
      apply Finset.sum_eq_zero
      intro z _
      cases z with
      | none => simp
      | some z =>
        by_cases hz : z = t
        · subst z
          simp [ht, hu]
        · simp [q, hq0 z hz]
    · rw [hrun, PMF.pure_apply_self, mul_one]
      have hnone : (q.map (Option.map (parityLift n b))) none = q none := by
        rw [PMF.map_apply, tsum_eq_single none]
        · simp
        · intro z hz
          cases z with
          | none => contradiction
          | some z => simp
      rw [hnone, Nat.cast_succ, add_mul, one_mul]
      have hterm : p (some b) * q none ≤ (n : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ r := by
        calc
          _ ≤ 1 * q none := by gcongr; exact p.coe_le_one _
          _ ≤ _ := by rw [one_mul]; exact hq1
      exact (add_le_add hp hterm).trans_eq (add_comm _ _)

/-- The mass of the correct slope is at least one minus the cumulative retry bound. -/
theorem slope_recovery_success {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (r n : ℕ) (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n))
    (hf : DihedralReflectionHides (2 ^ n) f s) :
    1 - (n : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ r ≤ slopeRecovery r n f (some s) := by
  classical
  let q := slopeRecovery r n f
  obtain ⟨hwrong, hfail⟩ := slope_recovery_law r n f s hf
  have ht := q.tsum_coe
  rw [tsum_fintype, Fintype.sum_option] at ht
  have hs : (∑ u : ZMod (2 ^ n), q (some u)) = q (some s) := by
    exact Finset.sum_eq_single s (fun u _ hu => hwrong u hu) (by simp)
  rw [hs] at ht
  exact tsub_le_iff_right.mpr (ht.symm.trans_le
    (by rw [add_comm (q none)]; exact add_le_add_right hfail _))

/-- The scan at the cutoff width bounds every scan in the bounded-width branch. -/
def scanQueryCap : ℕ := 2 ^ 1024 + 1

/-- Number of original oracle calls reserved per parity attempt. The scan evaluates the
reference and each rotation's reflected tag once. The sieve consumes its fresh records. -/
noncomputable def parityQueryLimit (n : ℕ) : ℕ :=
  if n ≤ 1024 then 2 ^ n + 1 else 24 * 2 ^ (3 * Nat.ceil (Real.sqrt (n - 1)))

/-- Worst-case query count of the full descent with at most `r` trials per level. -/
noncomputable def slopeQueryLimit (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => r * parityQueryLimit (n + 1) + slopeQueryLimit r n

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
/-- The scan and sieve schedule is bounded by a constant times the original descent ledger,
with a multiplicative factor for the trial cap. -/
theorem slope_query_bound (r n : ℕ) :
    slopeQueryLimit r n ≤ r * scanQueryCap * sourcePowerTwoQueryBudget n := by
  induction n with
  | zero => simp [slopeQueryLimit, sourcePowerTwoQueryBudget]
  | succ n ih =>
    let w := 24 * 2 ^ (3 * Nat.ceil (Real.sqrt (n : ℝ)))
    have hw : 1 ≤ w := Nat.succ_le_of_lt (by dsimp [w]; positivity)
    have hlocal : parityQueryLimit (n + 1) ≤ scanQueryCap * w := by
      unfold parityQueryLimit
      split_ifs with h
      · have hb : 2 ^ (n + 1) + 1 ≤ scanQueryCap :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (n := 2) (by decide) h) 1
        exact hb.trans
          (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left scanQueryCap hw)
      · have he : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
        rw [he]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have htrials : 1 ≤ sourceParityTrials (n + 1) := by simp [sourceParityTrials]; omega
    have hcost : r * parityQueryLimit (n + 1) ≤
        (r * scanQueryCap) * (sourceParityTrials (n + 1) * w) := by
      calc
        _ ≤ r * (scanQueryCap * w) := Nat.mul_le_mul_left r hlocal
        _ = (r * scanQueryCap) * w := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right w htrials)
    rw [slopeQueryLimit, sourcePowerTwoQueryBudget, Nat.mul_add]
    exact Nat.add_le_add hcost ih

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
/-- Uniform full-slope success and a square-root-exponential original-oracle query bound,
with an explicit multiplicative dependence on the retry cap. -/
theorem power_two_recovery {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (r n : ℕ) (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n)),
        DihedralReflectionHides (2 ^ n) f s →
        (∀ u ≠ s, slopeRecovery r n f (some u) = 0) ∧
        1 - (n : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ r ≤ slopeRecovery r n f (some s) ∧
        (slopeQueryLimit r n : ℝ) ≤ (r : ℝ) * C * (2 : ℝ) ^ (c * Real.sqrt n) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := sourceDescentQueryGrowth
  refine ⟨(scanQueryCap : ℝ) * C, c, ?_, hc, ?_⟩
  · exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hC
  intro r n f s hf
  refine ⟨(slope_recovery_law r n f s hf).1, slope_recovery_success r n f s hf, ?_⟩
  have hn : (slopeQueryLimit r n : ℝ) ≤
      (r : ℝ) * (scanQueryCap : ℝ) * (sourcePowerTwoQueryBudget n : ℝ) := by
    exact_mod_cast slope_query_bound r n
  exact hn.trans ((mul_le_mul_of_nonneg_left (hbound n) (by positivity)).trans_eq (by ring))

/-- Eight trials per width plus eight more suffice for at least one-half success of the
full descent. The resulting polynomial factor in the query bound preserves
square-root-exponential growth. -/
theorem linear_retry_success {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (n : ℕ) (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n))
    (hf : DihedralReflectionHides (2 ^ n) f s) :
    (1 / 2 : ℝ≥0∞) ≤ slopeRecovery (8 * (n + 1)) n f (some s) := by
  let r := 8 * (n + 1)
  have hpow : (1 : ℝ) + (r : ℝ) * (1 / 3) ≤ (4 / 3 : ℝ) ^ r := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 3 by norm_num) r
    convert h using 1
    norm_num
  have hreal : (n : ℝ) * (3 / 4 : ℝ) ^ r ≤ 1 / 2 := by
    have he : (3 / 4 : ℝ) ^ r = ((4 / 3 : ℝ) ^ r)⁻¹ := by
      rw [← inv_pow]
      norm_num
    rw [he, ← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < (4 / 3 : ℝ) ^ r)]
    have hr : (r : ℝ) = 8 * ((n : ℝ) + 1) := by simp [r]
    rw [hr] at hpow
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : (n : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ r ≤ (1 / 2 : ℝ≥0∞) := by
    refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp ?_
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div]
    exact hreal
  refine le_trans ?_ (slope_recovery_success r n f s hf)
  have hhalf : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    have hsum : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
      rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
      exact ENNReal.div_self (by norm_num) (by norm_num)
    calc
      _ = (1 / 2 : ℝ≥0∞) + 1 / 2 - 1 / 2 :=
        congrArg (fun y : ℝ≥0∞ => y - 1 / 2) hsum.symm
      _ = _ := ENNReal.add_sub_cancel_right (by finiteness : (1 / 2 : ℝ≥0∞) ≠ ∞)
  exact hhalf.symm.le.trans (tsub_le_tsub_left hb 1)

/-- Record the charged number of oracle calls together with the result of the parity retries.
Each pass spends the full fresh-record or scan budget before returning a bit or failure. -/
noncomputable def retryWithQueries (pass : PMF (Option Bool)) (calls : ℕ) :
    ℕ → PMF (Option Bool × ℕ)
  | 0 => PMF.pure (none, 0)
  | r + 1 => pass.bind fun
      | none => (retryWithQueries pass calls r).map fun (b, spent) => (b, calls + spent)
      | some b => PMF.pure (some b, calls)

/-- Forgetting the query count preserves the parity retry distribution. -/
theorem retry_with_queries_output (pass : PMF (Option Bool)) (calls r : ℕ) :
    (retryWithQueries pass calls r).map Prod.fst = retryParity pass r := by
  induction r with
  | zero => simp [retryWithQueries, retryParity, PMF.pure_map]
  | succ r ih =>
    rw [retryWithQueries, PMF.map_bind, retryParity]
    congr 1
    funext b
    cases b with
    | none => rw [PMF.map_comp, ← ih]; rfl
    | some b => rw [PMF.pure_map]

/-- Every trace of the retry program uses at most the specified number of passes times their
query price. -/
theorem retry_with_queries_bound (pass : PMF (Option Bool)) (calls r : ℕ)
    (x : Option Bool × ℕ) (hx : x ∈ (retryWithQueries pass calls r).support) :
    x.2 ≤ r * calls := by
  induction r generalizing x with
  | zero =>
    have h : x = (none, 0) := by simpa [retryWithQueries] using hx
    simp [h]
  | succ r ih =>
    rw [retryWithQueries] at hx
    obtain ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    cases b with
    | none =>
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
      simp only [Nat.succ_mul]
      exact Nat.add_le_add_left (ih y hy) calls |>.trans_eq (Nat.add_comm _ _)
    | some b =>
      have h : x = (some b, calls) := by simpa using hb
      simp only [h, Nat.succ_mul]
      exact Nat.le_add_left _ _

/-- The oracle-driven slope recovery returns the decoded slope and the charges accumulated
along that actual branch. A restriction reuses the supplied oracle at an embedded input. -/
noncomputable def meteredSlopeRecovery {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (r : ℕ) : (n : ℕ) → (DihedralReg (2 ^ n) → S) → PMF (Option (ZMod (2 ^ n)) × ℕ)
  | 0, _ => PMF.pure (some 0, 0)
  | n + 1, f =>
      (retryWithQueries (parityPass (n + 1) f) (parityQueryLimit (n + 1)) r).bind fun
        | (none, calls) => PMF.pure (none, calls)
        | (some b, calls) => (meteredSlopeRecovery r n (parityRestrictedOracle n f b)).map
            fun (s, spent) => (s.map (parityLift n b), calls + spent)

/-- The output marginal of the metered run equals the distribution in the full-slope
success theorem. -/
theorem metered_slope_output {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (r n : ℕ) (f : DihedralReg (2 ^ n) → S) :
    (meteredSlopeRecovery r n f).map Prod.fst = slopeRecovery r n f := by
  induction n with
  | zero => simp [meteredSlopeRecovery, slopeRecovery, PMF.pure_map]
  | succ n ih =>
    rw [meteredSlopeRecovery, PMF.map_bind, slopeRecovery, ← retry_with_queries_output
      (parityPass (n + 1) f) (parityQueryLimit (n + 1)) r, PMF.bind_map]
    congr 1
    funext x
    obtain ⟨b, calls⟩ := x
    cases b with
    | none =>
      rw [PMF.pure_map]
      rfl
    | some b =>
      simp only [Function.comp_apply]
      rw [PMF.map_comp, ← ih, PMF.map_comp]
      rfl

/-- Every trace of the metered run satisfies the worst-case query limit, including traces
that terminate when a parity readout fails. -/
theorem metered_slope_query_bound {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (r n : ℕ) (f : DihedralReg (2 ^ n) → S) (x : Option (ZMod (2 ^ n)) × ℕ)
    (hx : x ∈ (meteredSlopeRecovery r n f).support) :
    x.2 ≤ slopeQueryLimit r n := by
  induction n with
  | zero =>
    have h : x = (some 0, 0) := by simpa [meteredSlopeRecovery] using hx
    simp [h, slopeQueryLimit]
  | succ n ih =>
    rw [meteredSlopeRecovery] at hx
    obtain ⟨⟨b, calls⟩, hcalls, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    have hbudget := retry_with_queries_bound _ _ _ _ hcalls
    cases b with
    | none =>
      have h : x = (none, calls) := by simpa using hx
      exact h ▸ hbudget.trans (Nat.le_add_right _ _)
    | some b =>
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact Nat.add_le_add hbudget (ih (parityRestrictedOracle n f b) y hy)

/-- The same metered execution recovers the full hidden slope with at least one-half
probability, returns no incorrect slope, and has a square-root-exponential bound on every
trace's original-oracle query count. -/
theorem metered_power_two_recovery {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (f : DihedralReg (2 ^ n) → S) (s : ZMod (2 ^ n)),
        DihedralReflectionHides (2 ^ n) f s →
        let p := meteredSlopeRecovery (8 * (n + 1)) n f
        (1 / 2 : ℝ≥0∞) ≤ p.map Prod.fst (some s) ∧
        (∀ u ≠ s, p.map Prod.fst (some u) = 0) ∧
        ∀ x ∈ p.support,
          (x.2 : ℝ) ≤ (↑(8 * (n + 1) : ℕ) : ℝ) * C * (2 : ℝ) ^ (c * Real.sqrt n) := by
  obtain ⟨C, c, hc, hcp, hmain⟩ := power_two_recovery (S := S)
  refine ⟨C, c, hc, hcp, ?_⟩
  intro n f s hf p
  obtain ⟨hzero, _, hquery⟩ := hmain (8 * (n + 1)) n f s hf
  have houtput : p.map Prod.fst = slopeRecovery (8 * (n + 1)) n f := metered_slope_output _ _ _
  rw [houtput]
  refine ⟨linear_retry_success n f s hf, hzero, ?_⟩
  intro x hx
  exact (Nat.cast_le.mpr (metered_slope_query_bound _ _ _ _ hx)).trans hquery

end Qatlib.Papers.DihHSPSieve03.SourceReduction
