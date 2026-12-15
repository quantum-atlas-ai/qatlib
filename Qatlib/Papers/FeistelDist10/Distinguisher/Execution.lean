/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.FairRandomBits.FiniteCoinExecution
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.BooleanSimonSampling
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.CountedSimonDecoder
public import Qatlib.Papers.SimonSymKey16.FeistelPeriod.Algebra
public import Qatlib.Papers.SimonSymKey16.RandomAnalysis.RandomProjection

@[expose] public section

/-!
# A three-round Feistel distinguisher

The two slices in [KuwakadoMorii2010], Section III, give a strict Simon promise on
the Feistel branch. The checked sampling block uses fresh Simon samples and a
separately drawn verification input. A reversible implementation of the projected
label cleans its scratch with a second call to the full forward XOR oracle.

* [Kuwakado and Morii, 2010](https://doi.org/10.1109/ISIT.2010.5513654)
-/

namespace Qatlib.Papers.FeistelDist10

open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.HspRecovery.Distinguisher
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.SimonSymKey16.FeistelPeriod
open Qatlib.Papers.SimonSymKey16.RandomAnalysis
open scoped ENNReal

variable {n : ℕ}

/-- The branch bit followed by the first input half is the Simon register. -/
abbrev Input (n : ℕ) := BooleanVec (n + 1)

/-- The unprojected permutation acts on two binary halves. -/
abbrev Halves (n : ℕ) := Block n × Block n

/-- The source oracle input is the payload followed by the block selected by the leading bit. -/
def oracleInput (α β : Block n) (x : Input n) : Halves n :=
  (Fin.tail x, if x 0 = 0 then α else β)

/-- The mask is the other fixed block, as in Section III-A. -/
def oppositeMask (α β : Block n) (x : Input n) : Block n :=
  if x 0 = 0 then β else α

/-- The Simon label keeps the first output half and adds the opposite fixed block. -/
def label (V : Halves n → Halves n) (α β : Block n) (x : Input n) : Block n :=
  (V (oracleInput α β x)).1 + oppositeMask α β x

/-- The period toggles the selector and adds the difference of the two first-round outputs. -/
def period (P₁ : Block n → Block n) (α β : Block n) : Input n :=
  Fin.cons 1 (P₁ α + P₁ β)

/-- The full three-round formula of [KuwakadoMorii2010], Eq. (1). -/
def feistel (P₁ P₂ P₃ : Block n → Block n) (u : Halves n) : Halves n :=
  feistel3 P₁ P₂ P₃ u.1 u.2

/-- The tag erased by forgetting which slice an input belonged to. The second
round acts on this tag before the common output translation. -/
def sliceArgument (P₁ : Block n → Block n) (α β : Block n) (x : Input n) : Block n :=
  (oracleInput α β x).1 + P₁ (oracleInput α β x).2

/-- The third round drops out of the projected label and both slices have the
same output translation. -/
theorem feistel_label (P₁ P₂ P₃ : Block n → Block n) (α β : Block n) (x : Input n) :
    label (feistel P₁ P₂ P₃) α β x = P₂ (sliceArgument P₁ α β x) + (α + β) := by
  by_cases hx : x 0 = 0 <;>
    simp only [label, feistel, feistel3_fst, feistelFirstHalf, sliceArgument,
      oracleInput, oppositeMask, hx, ite_true, ite_false] <;> abel

/-- A nonzero selector scalar is one. -/
private theorem scalar_one_of_ne_zero {b : ZMod 2} (hb : b ≠ 0) : b = 1 := by
  fin_cases b
  · exact (hb rfl).elim
  · rfl

/-- The selector and payload together determine the input register. -/
private theorem input_ext {x y : Input n} (hhead : x 0 = y 0)
    (htail : Fin.tail x = Fin.tail y) : x = y := by
  funext i
  refine Fin.cases hhead (fun j => congrFun htail j) i

/-- For distinct slice inputs, the exact collisions are the pairs separated by
the nonzero period. The diagonal is included in the full Simon promise.
See [KuwakadoMorii2010], Appendix, Lemma 1. -/
theorem feistel_label_simon_promise (P₁ P₂ P₃ : Block n → Block n)
    (hP₂ : Function.Injective P₂) (α β : Block n) :
    BooleanSimonPromise (label (feistel P₁ P₂ P₃) α β) (period P₁ α β) := by
  intro x y
  rw [feistel_label, feistel_label, add_left_inj, hP₂.eq_iff]
  by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0
  · simp only [sliceArgument, oracleInput, hx, hy, ite_true, add_left_inj]
    constructor
    · exact fun h => Or.inl (input_ext (hx.trans hy.symm) h)
    · rintro (rfl | h)
      · rfl
      · have hh := congrFun h 0
        simp [period, hx, hy] at hh
  · have hy₁ := scalar_one_of_ne_zero hy
    simp only [sliceArgument, oracleInput, hx, hy, ite_true, ite_false]
    constructor
    · intro h
      apply Or.inr
      apply input_ext
      · simp [period, hx, hy₁, CharTwo.add_self_eq_zero]
      · change Fin.tail x = Fin.tail y + (P₁ α + P₁ β)
        rw [add_comm (P₁ α), ← add_assoc, ← h, block_add_self_add]
    · rintro (rfl | h)
      · exact (hy hx).elim
      · have ht := congrArg Fin.tail h
        change Fin.tail x = Fin.tail y + (P₁ α + P₁ β) at ht
        rw [ht, add_shift_cancel_left]
  · have hx₁ := scalar_one_of_ne_zero hx
    simp only [sliceArgument, oracleInput, hx, hy, ite_true, ite_false]
    constructor
    · intro h
      apply Or.inr
      apply input_ext
      · simp [period, hx₁, hy]
      · change Fin.tail x = Fin.tail y + (P₁ α + P₁ β)
        rw [← add_assoc, ← h, block_add_self_add]
    · rintro (rfl | h)
      · exact (hx hy).elim
      · have ht := congrArg Fin.tail h
        change Fin.tail x = Fin.tail y + (P₁ α + P₁ β) at ht
        rw [ht, add_shift_cancel_right]
  · have hx₁ := scalar_one_of_ne_zero hx
    have hy₁ := scalar_one_of_ne_zero hy
    simp only [sliceArgument, oracleInput, hx, hy, ite_false, add_left_inj]
    constructor
    · exact fun h => Or.inl (input_ext (hx₁.trans hy₁.symm) h)
    · rintro (rfl | h)
      · rfl
      · have hh := congrFun h 0
        simp [period, hx₁, hy₁, CharTwo.add_self_eq_zero] at hh

/-- The period is nonzero even before using injectivity of the first round. -/
theorem period_ne_zero (P₁ : Block n → Block n) (α β : Block n) :
    period P₁ α β ≠ 0 := by
  intro h
  have hh := congrFun h 0
  simp [period] at hh

open scoped Classical in
/-- A single circuit readout is uniform on the annihilator of the Feistel
period and gives zero mass to every nonorthogonal row. -/
theorem feistel_sample_law (P₁ P₂ P₃ : Block n → Block n)
    (hP₂ : Function.Injective P₂) (α β : Block n) (y : Reg (n + 1)) :
    MarginalProbLeft
      (Run (AddOracle (label (feistel P₁ P₂ P₃) α β))
        (hiddenSubgroupSamplingCircuit (R := Block n) (booleanCharacterEquiv (n + 1)).toEquiv)
        (TensorState (Uniform (Input n)) (Ket 0)))
      {regBooleanEquiv (n + 1) y} =
      if booleanDot (period P₁ α β) (regBooleanEquiv (n + 1) y) = 0 then
        1 / (Fintype.card (characterAnnihilator (booleanSimonSubgroup (period P₁ α β))) : ℝ)
      else 0 :=
  marginalProbLeft_hiddenSubgroupSampling_simonReg_singleton _ _
    (feistel_label_simon_promise P₁ P₂ P₃ hP₂ α β) y

/-- The answer register keeps the requested label and a two-half scratch register. -/
abbrev Registers (n : ℕ) := Input n × (Block n × Halves n)

/-- The routed full forward XOR query keeps the label register unchanged. -/
noncomputable def routedOracle (V : Halves n → Halves n) (α β : Block n) :
    Matrix (Registers n) (Registers n) ℂ :=
  AddOracle fun x => (0, V (oracleInput α β x))

/-- The reversible middle step copies the first scratch half and applies the
opposite mask. -/
def copyMasked (α β : Block n) (q : Registers n) : Registers n :=
  (q.1, (q.2.1 + q.2.2.1 + oppositeMask α β q.1, q.2.2))

/-- Applying the copy-and-mask stage twice erases its action. -/
theorem copyMasked_involutive (α β : Block n) : Function.Involutive (copyMasked α β) := by
  rintro ⟨x, y, w⟩
  have hs := block_add_self (w.1 + oppositeMask α β x)
  simpa [copyMasked, add_assoc] using hs

/-- Compute both output halves, transfer the wanted half, then uncompute both. -/
noncomputable def cleanWord (α β : Block n) : Circuit (Registers n) :=
  [.query, .gate (permMatrix (copyMasked α β)), .query]

/-- Both calls are forward XOR-oracle calls. The second restores the input
scratch to zero and the label remains in the answer register. -/
theorem clean_label_query (V : Halves n → Halves n) (α β : Block n)
    (x : Input n) (y : Block n) :
    Run (routedOracle V α β) (cleanWord α β) (Ket (x, (y, 0))) =
      Ket (x, (y + label V α β x, 0)) := by
  simp only [cleanWord, run_query, run_gate, run_nil, routedOracle,
    applyGate_addOracle_ket, applyGate_permMatrix_ket (copyMasked_involutive α β),
    Prod.add_def, add_zero, zero_add, copyMasked, label, block_add_self, add_assoc]
  rfl

/-- On the zero-scratch subspace the two full queries implement the same
additive oracle used by the Simon sampler. This equality holds for arbitrary
input amplitudes, including correlated selector and answer registers. -/
theorem clean_query_amplitude (V : Halves n → Halves n) (α β : Block n)
    (ψ : QState (Input n × Block n)) (x : Input n) (y : Block n) (w : Halves n) :
    Run (routedOracle V α β) (cleanWord α β)
        (fun q => if q.2.2 = 0 then ψ (q.1, q.2.1) else 0) (x, (y, w)) =
      if w = 0 then ApplyGate (AddOracle (label V α β)) ψ (x, y) else 0 := by
  let v := V (oracleInput α β x)
  have hw : w - v - v = w := by
    rw [sub_sub, Prod.add_def, block_add_self, block_add_self]
    exact sub_zero w
  have hneg (z : Block n) : -z = z := by
    exact neg_eq_of_add_eq_zero_left (block_add_self z)
  simp only [cleanWord, run_query, run_gate, run_nil, routedOracle, applyGate_addOracle,
    applyGate_permMatrix (copyMasked_involutive α β), Prod.sub_def, sub_zero, copyMasked]
  change (if w - v - v = 0 then ψ (x, y + (w - v).1 + oppositeMask α β x) else 0) = _
  rw [hw]
  split_ifs with hw₀
  · subst w
    simp [label, v, sub_eq_add_neg, hneg, add_assoc]
  · rfl

/-- A lookup at a basis input needs one full call. Classical readout can
discard the second half and add the known mask without uncomputing. -/
theorem basis_label_query (V : Halves n → Halves n) (α β : Block n) (x : Input n) :
    Run (routedOracle V α β) ([.query] : Circuit (Registers n)) (Ket (x, (0, 0))) =
      Ket (x, (0, V (oracleInput α β x))) := by
  simp [routedOracle, applyGate_addOracle_ket]

/-- The clean projected word has exactly two paid full queries. -/
theorem clean_word_queries (α β : Block n) : QueryCount (cleanWord α β) = 2 := rfl

/-- A preselected cross-slice pair has exact collision probability
`2^n / (2^(2*n) - 1)` under a uniform full permutation.
The changed output half forces a different first component. -/
theorem fixed_cross_slice_collision (α β : Block n) (hαβ : α ≠ β)
    (x y : Input n) (hxy : x 0 ≠ y 0) :
    uniformFraction (Equiv.Perm (Halves n))
      (fun V => label V α β x = label V α β y) =
        (2 : ℝ)^n / (((2 : ℝ)^n)^2 - 1) := by
  have hn : 1 < Fintype.card (Block n) :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨α, β, hαβ⟩⟩
  have hflags : (x 0 = 0) ≠ (y 0 = 0) := by
    intro h
    by_cases hx : x 0 = 0
    · exact hxy (hx.trans ((Eq.mp h) hx).symm)
    · exact hxy ((scalar_one_of_ne_zero hx).trans
        (scalar_one_of_ne_zero (fun hy => hx ((Eq.mpr h) hy))).symm)
  have hsel : (oracleInput α β x).2 ≠ (oracleInput α β y).2 := by
    unfold oracleInput
    by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0 <;>
      simp_all [Ne.symm hαβ]
  have hmask : oppositeMask α β x ≠ oppositeMask α β y := by
    unfold oppositeMask
    by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0 <;>
      simp_all [Ne.symm hαβ]
  unfold label
  rw [shifted_projection_collision_fraction hn _ _ (fun h => hsel (congrArg Prod.snd h)),
    ite_eq_right hmask]
  simp [Block]

/-- Verification rejects an absent candidate, and accepts a present candidate
only when its leading bit is one and the independently chosen pair collides. -/
def verifyAt (f : Input n → Block n) (u : Input n) : Option (Reg (n + 1)) → Bool
  | none => false
  | some s =>
      let t := regBooleanEquiv (n + 1) s
      decide (t 0 = 1 ∧ f (u + t) = f u)

/-- The bounded decision block draws fresh circuit samples, applies Gaussian
decoding and performs the source comparison at a uniform verification input. -/
noncomputable def decisionBlock (V : Halves n → Halves n) (α β : Block n) (k : ℕ) : PMF Bool :=
  let f := label V α β
  (simonDecodedRun f (n + 1 + k)).1.bind fun candidate =>
    (PMF.uniformOfFintype' (Input n)).map fun u => verifyAt f u candidate

/-- The true Feistel period passes the comparison at every verification input. -/
theorem verify_feistel_period (P₁ P₂ P₃ : Block n → Block n) (hP₂ : Function.Injective P₂)
    (α β : Block n) (u : Input n) :
    verifyAt (label (feistel P₁ P₂ P₃) α β) u
      (some ((regBooleanEquiv (n + 1)).symm (period P₁ α β))) = true := by
  have h := (feistel_label_simon_promise P₁ P₂ P₃ hP₂ α β (u + period P₁ α β) u).2
    (Or.inr rfl)
  have hhead : period P₁ α β 0 = 1 := by simp [period]
  simp [verifyAt, hhead, h]

/-- The joint circuit-and-verification block accepts the Feistel branch with
probability at least `1 - 2^(-k)` after `n + 1 + k` samples. -/
theorem decision_feistel_success (P₁ P₂ P₃ : Block n → Block n)
    (hP₂ : Function.Injective P₂) (α β : Block n) (k : ℕ) :
    ENNReal.ofReal (1 - (1 / 2 : ℝ)^k) ≤ decisionBlock (feistel P₁ P₂ P₃) α β k true := by
  let s := (regBooleanEquiv (n + 1)).symm (period P₁ α β)
  let f := label (feistel P₁ P₂ P₃) α β
  have hf : BooleanSimonPromise f (regBooleanEquiv (n + 1) s) := by
    simpa only [s, Equiv.apply_symm_apply] using feistel_label_simon_promise P₁ P₂ P₃ hP₂ α β
  refine (simon_gaussian_accessible_budget f s k hf).1.trans ?_
  have hmap :
      (PMF.uniformOfFintype' (Input n)).map (fun u => verifyAt f u (some s)) =
        PMF.pure true := by
    have hfun : (fun u => verifyAt f u (some s)) = Function.const (Input n) true :=
      funext (verify_feistel_period P₁ P₂ P₃ hP₂ α β)
    rw [hfun, PMF.map_const]
  rw [decisionBlock, PMF.bind_apply]
  calc
    (simonDecodedRun f (n + 1 + k)).1 (some s) =
        (simonDecodedRun f (n + 1 + k)).1 (some s) *
          ((PMF.uniformOfFintype' (Input n)).map (fun u => verifyAt f u (some s))) true := by
      rw [hmap, PMF.pure_apply_self, mul_one]
    _ ≤ _ := ENNReal.le_tsum (f := fun a =>
      (simonDecodedRun f (n + 1 + k)).1 a *
        ((PMF.uniformOfFintype' (Input n)).map (fun u => verifyAt f u a)) true) (some s)

/-- The exact acceptance mass is the average of the verification masses
weighted by the decoded distribution for the same permutation. -/
theorem decision_acceptance (V : Halves n → Halves n) (α β : Block n) (k : ℕ) :
    decisionBlock V α β k true =
      ∑' candidate, (simonDecodedRun (label V α β) (n + 1 + k)).1 candidate *
        ((PMF.uniformOfFintype' (Input n)).map
          (fun u => verifyAt (label V α β) u candidate)) true :=
  PMF.bind_apply _ _ _

/-- Conditional on a leading-one decoded candidate, the fresh comparison
has exactly the fraction of base inputs for which that shift collides. -/
theorem verification_mass (V : Halves n → Halves n) (α β : Block n) (s : Reg (n + 1))
    (hs : regBooleanEquiv (n + 1) s 0 = 1) :
    ((PMF.uniformOfFintype' (Input n)).map
      (fun u => verifyAt (label V α β) u (some s))) true =
      ((Finset.univ.filter (fun u =>
        label V α β (u + regBooleanEquiv (n + 1) s) = label V α β u)).card : ℝ≥0∞) /
        Fintype.card (Input n) := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [verifyAt, hs, true_and, eq_comm (a := true), decide_eq_true_eq,
    PMF.uniformOfFintype'_apply]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

/-- If each leading-one shift collides at verification with probability at
most `ε` for this oracle, the full adaptive decision block also accepts with
probability at most `ε`. -/
theorem decision_acceptance_le (V : Halves n → Halves n) (α β : Block n) (k : ℕ)
    (ε : ℝ≥0∞) (h : ∀ s : Reg (n + 1), regBooleanEquiv (n + 1) s 0 = 1 →
      ((PMF.uniformOfFintype' (Input n)).map
        (fun u => verifyAt (label V α β) u (some s))) true ≤ ε) :
    decisionBlock V α β k true ≤ ε := by
  rw [decision_acceptance]
  calc
    _ ≤ ∑' candidate, (simonDecodedRun (label V α β) (n + 1 + k)).1 candidate * ε := by
      apply ENNReal.tsum_le_tsum
      intro candidate
      refine mul_le_mul_right ?_ _
      cases candidate with
      | none => simp [verifyAt]
      | some s =>
        by_cases hs : regBooleanEquiv (n + 1) s 0 = 1
        · exact h s hs
        · have hconst : (fun u => verifyAt (label V α β) u (some s)) =
              Function.const (Input n) false := by
            funext u
            change decide (regBooleanEquiv (n + 1) s 0 = 1 ∧
              label V α β (u + regBooleanEquiv (n + 1) s) = label V α β u) = false
            simp only [hs, false_and, decide_false]
          rw [hconst, PMF.map_const]
          simp
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The paid forward-query ledger for a fixed block, including the two
basis evaluations for verification. -/
noncomputable def paidQueries (V : Halves n → Halves n) (α β : Block n) (k : ℕ) : ℕ :=
  (simonDecodedRun (label V α β) (n + 1 + k)).2.1 * QueryCount (cleanWord α β) +
    QueryCount ([.query, .query] : Circuit (Registers n))

/-- A block uses exactly `2*(n+k)+4` full forward calls when both verification
queries are executed also on a failed decode (with a dummy input). -/
theorem paid_queries_eq (V : Halves n → Halves n) (α β : Block n) (k : ℕ) :
    paidQueries V α β k = 2 * (n + k) + 4 := by
  unfold paidQueries
  rw [(simon_actual_preparation_and_quantum_cost (label V α β) (n + 1 + k)).2.2.2.2,
    clean_word_queries]
  change (n + 1 + k) * 2 + 2 = _
  omega

/-- With slack `n`, one and the same bounded block uses `4*n+4` full calls
and accepts Feistel with probability at least `1 - 2^(-n)`. Its acceptance
against any other oracle is bounded by that oracle's worst verification mass. -/
theorem linear_query_decision (P₁ P₂ P₃ : Block n → Block n) (hP₂ : Function.Injective P₂)
    (α β : Block n) (V : Halves n → Halves n) (ε : ℝ≥0∞)
    (h : ∀ s : Reg (n + 1), regBooleanEquiv (n + 1) s 0 = 1 →
      ((PMF.uniformOfFintype' (Input n)).map
        (fun u => verifyAt (label V α β) u (some s))) true ≤ ε) :
    paidQueries (feistel P₁ P₂ P₃) α β n = 4 * n + 4 ∧
      paidQueries V α β n = 4 * n + 4 ∧
      ENNReal.ofReal (1 - (1 / 2 : ℝ)^n) ≤ decisionBlock (feistel P₁ P₂ P₃) α β n true ∧
      decisionBlock V α β n true ≤ ε := by
  refine ⟨?_, ?_, decision_feistel_success P₁ P₂ P₃ hP₂ α β n,
    decision_acceptance_le V α β n ε h⟩ <;>
    rw [paid_queries_eq] <;> omega

/-- The valid permutation that swaps the two blocks makes the opposite-mask
projection constant. This gives a random-branch instance without a unique
Simon period and with only zero-frequency observations. -/
theorem swapped_halves_constant (α β : Block n) (x : Input n) :
    label (Equiv.prodComm (Block n) (Block n)) α β x = α + β := by
  by_cases hx : x 0 = 0 <;>
    simp [label, oracleInput, oppositeMask, hx, add_comm]

end Qatlib.Papers.FeistelDist10
