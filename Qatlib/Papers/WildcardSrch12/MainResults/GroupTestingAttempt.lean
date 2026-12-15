/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT
public import Qatlib.Papers.WildcardSrch12.MainResults.Sampling
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# A verified sampling attempt for combinatorial group testing

[AmbainisMontanaro2014], Section 4, samples independently, uses one query
in a Walsh readout, and verifies the singleton candidate with an ordinary
group test. We implement the masked query and the verification for any input
weight. The independent sampling law yields an exact isolated-hit mass and a
lower bound on verified progress.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.WildcardSrch12.MainResults

open Matrix
open scoped BigOperators
open Qatlib.Papers.WildcardSrch12.MainResults
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT
open Qatlib.Papers.WildcardSrch12.MainResults.GroupTesting
open Qatlib.Foundations.PureStateMath

variable {n : ℕ}

/-- The selected coordinates of a bit register. -/
def coordinates (z : BitStr n) : Finset (Fin n) := Finset.univ.filter fun i => z i

/-- Select the sampled indices that have not already been learned. -/
def maskSet (known : Finset (Fin n)) (sample : BitStr n) : Finset (Fin n) :=
  coordinates sample \ known

/-- Permitted group tests are restricted to the sampled unknown positions. -/
def restrictedQuery (oracle : Finset (Fin n) → Bool) (known : Finset (Fin n))
    (sample query : BitStr n) : Bool :=
  oracle (coordinates query ∩ maskSet known sample)

/-- The restricted query is exactly the original oracle for the masked assignment. -/
theorem restricted_query_correct (x : BitStr n) (known : Finset (Fin n))
    (sample query : BitStr n) :
    restrictedQuery (cgtReply x) known sample query =
      cgtReply (embedOn x (maskSet known sample)) (coordinates query) := by
  unfold restrictedQuery cgtReply
  congr 1
  apply propext
  simp only [Finset.mem_inter, embedOn]
  constructor
  · rintro ⟨i, ⟨hi, hm⟩, hx⟩
    exact ⟨i, hi, by simp [hm, hx]⟩
  · rintro ⟨i, hi, h⟩
    by_cases hm : i ∈ maskSet known sample
    · exact ⟨i, ⟨hi, hm⟩, by simpa [hm] using h⟩
    · simp [hm] at h

/-- The single masked phase query between preparation and Walsh readout. -/
def maskedPhase (oracle : Finset (Fin n) → Bool) (known : Finset (Fin n))
    (sample : BitStr n) : Matrix (BitStr n) (BitStr n) ℂ :=
  diagonal fun query => if restrictedQuery oracle known sample query then (-1 : ℂ) else 1

/-- The answer-bit permutation for a single group-oracle call. -/
def maskedAnswer (oracle : Finset (Fin n) → Bool) (known : Finset (Fin n))
    (sample : BitStr n) (a : BitStr n × Bool) : BitStr n × Bool :=
  (a.1, a.2 ^^ restrictedQuery oracle known sample a.1)

/-- On the minus-state answer register, one ordinary bit query gives exactly the
data-register phase used by the attempt. -/
theorem masked_bit_kickback (oracle : Finset (Fin n) → Bool) (known : Finset (Fin n))
    (sample : BitStr n) (ψ : QState (BitStr n)) :
    let minus := fun b : Bool => (Real.sqrt 2 : ℂ)⁻¹ * (if b then -1 else 1)
    ApplyGate (Qatlib.Foundations.PureStateMath.permMatrix (maskedAnswer oracle known sample))
      (fun a => ψ a.1 * minus a.2) =
      fun a => ApplyGate (maskedPhase oracle known sample) ψ a.1 * minus a.2 := by
  dsimp only
  have hinv : Function.Involutive (maskedAnswer oracle known sample) := by
    rintro ⟨q, b⟩
    cases b <;> cases h : restrictedQuery oracle known sample q <;> simp [maskedAnswer, h]
  funext a
  rcases a with ⟨q, b⟩
  rw [applyGate_permMatrix hinv]
  simp only [maskedAnswer, ApplyGate, maskedPhase, Matrix.mulVec_diagonal]
  by_cases h : restrictedQuery oracle known sample q = true
  · cases b <;> simp [h]
  · have hf := Bool.eq_false_of_not_eq_true h
    cases b <;> simp [hf]

/-- The attempt has one masked phase query. Its other transformations are fixed
Hadamard matrices. -/
def attemptState (oracle : Finset (Fin n) → Bool) (known : Finset (Fin n))
    (sample : BitStr n) : QState (BitStr n) :=
  ApplyGate (HadamardN n)ᴴ
    (ApplyGate (maskedPhase oracle known sample) (Uniform (BitStr n)))

/-- The sampler's state is normalized for every mask and every group oracle. -/
theorem attempt_normalized (oracle : Finset (Fin n) → Bool) (known : Finset (Fin n))
    (sample : BitStr n) : Normalized (attemptState oracle known sample) := by
  have hphase : maskedPhase oracle known sample ∈ Matrix.unitaryGroup (BitStr n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, maskedPhase, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext u
    by_cases hu : restrictedQuery oracle known sample u <;> simp [hu]
  apply normalized_applyGate
  · simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.star_mem (hadamardN_unitary n)
  · exact normalized_applyGate hphase (normalized_uniform Fintype.card_pos)

/-- A mask containing at most one unknown marked index is decoded with certainty
by the one-query stage, even when the original register has arbitrary weight. -/
theorem masked_attempt_exact (x : BitStr n) (known : Finset (Fin n)) (sample : BitStr n)
    (hw : bitWeight (embedOn x (maskSet known sample)) ≤ 1) :
    attemptState (cgtReply x) known sample = Ket (embedOn x (maskSet known sample)) := by
  let z := embedOn x (maskSet known sample)
  have hphase : ApplyGate (maskedPhase (cgtReply x) known sample) (Uniform (BitStr n)) =
      ApplyGate (HadamardN n) (Ket z) := by
    funext u
    have hcol : ApplyGate (HadamardN n) (Ket z) u = HadamardN n u z := by
      simp [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, mul_ite]
    have hu : Uniform (BitStr n) u = ((Real.sqrt 2 : ℂ)⁻¹) ^ n := by
      rw [← applyGate_hadamardN_ket_zero n]
      exact congrFun (hadamardN_mulVec_ket_zero (n := n)) u
    have hsign := congrArg Complex.ofReal (cgtPhaseFunction_eq_walshKernel z hw u)
    rw [walshKernel_comm z u] at hsign
    have hsign' : (if cgtReply z (coordinates u) then (-1 : ℂ) else 1) =
        ∏ i, if u i && z i then (-1 : ℂ) else 1 := by
      calc
        _ = Complex.ofReal (cgtPhaseFunction z u) := by
          change _ = Complex.ofReal (if cgtReply z (coordinates u) then (-1 : ℝ) else 1)
          by_cases hq : cgtReply z (coordinates u) = true <;> simp [hq]
        _ = Complex.ofReal (walshKernel u z) := hsign
        _ = _ := by
          unfold walshKernel
          change Complex.ofRealHom (∏ i, if u i && z i then (-1 : ℝ) else 1) = _
          rw [map_prod]
          apply Finset.prod_congr rfl
          intro i _
          by_cases hb : (u i && z i) = true <;> simp [hb]
    rw [hcol, hadamardN_apply]
    simp only [ApplyGate, maskedPhase, Matrix.mulVec_diagonal]
    rw [restricted_query_correct, hu, hsign', mul_comm]
  have hunit : (HadamardN n)ᴴ * HadamardN n = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (hadamardN_unitary n)
  rw [attemptState, hphase]
  change _ = Ket z
  simp [ApplyGate, Matrix.mulVec_mulVec, hunit]

/-- Verify a singleton candidate that is not known yet. The second result counts
the optional classical group query in addition to the one phase query. -/
def verifyCandidate (oracle : Finset (Fin n) → Bool) (known : Finset (Fin n))
    (candidate : BitStr n) : Finset (Fin n) × ℕ :=
  let s := coordinates candidate
  if s.card = 1 ∧ Disjoint s known then
    (if oracle s then known ∪ s else known, 1)
  else (known, 0)

/-- The verifier cannot add a false positive, and consumes at most one more
group query. -/
theorem verification_sound (x : BitStr n) (known : Finset (Fin n))
    (candidate : BitStr n) (hk : known ⊆ coordinates x) :
    (verifyCandidate (cgtReply x) known candidate).1 ⊆ coordinates x ∧
      1 + (verifyCandidate (cgtReply x) known candidate).2 ≤ 2 := by
  classical
  unfold verifyCandidate
  dsimp only
  split
  next h =>
    by_cases hq : cgtReply x (coordinates candidate) = true
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h.1
      have hb : x i = true := by simpa [hi, cgtReply] using hq
      have hsub : coordinates candidate ⊆ coordinates x := by
        rw [hi]
        exact Finset.singleton_subset_iff.mpr (by simp [coordinates, hb])
      simp [hq, Finset.union_subset hk hsub]
    · simp [hq, hk]
  · simp [hk]

/-- The unlearned marked positions. -/
def remaining (x : BitStr n) (known : Finset (Fin n)) : Finset (Fin n) :=
  coordinates x \ known

/-- If the only sampled unknown mark is `i`, the verified candidate adds exactly `i`. -/
theorem isolated_attempt_adds (x : BitStr n) (known : Finset (Fin n)) (sample : BitStr n)
    (i : Fin n) (hi : i ∈ remaining x known)
    (hS : ∀ j ∈ remaining x known, sample j = true ↔ j = i) :
    let z := embedOn x (maskSet known sample)
    attemptState (cgtReply x) known sample = Ket z ∧
      verifyCandidate (cgtReply x) known z = (insert i known, 1) := by
  have hx : x i = true := by
    simpa [remaining, coordinates] using (Finset.mem_sdiff.mp hi).1
  have hki : i ∉ known := (Finset.mem_sdiff.mp hi).2
  let z := embedOn x (maskSet known sample)
  have hz (j : Fin n) : z j = true ↔ j ∈ remaining x known ∧ sample j = true := by
    by_cases hkj : j ∈ known <;> by_cases hsj : sample j <;>
      simp [z, maskSet, remaining, coordinates, hkj, hsj]
  have hsingle : coordinates z = {i} := by
    ext j
    simp only [coordinates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hz]
    exact ⟨fun h => (hS j h.1).mp h.2, fun h => h ▸ ⟨hi, (hS i hi).mpr rfl⟩⟩
  have hw : bitWeight z ≤ 1 := by
    change (coordinates z).card ≤ 1
    simp [hsingle]
  constructor
  · exact masked_attempt_exact x known sample hw
  · change verifyCandidate (cgtReply x) known z = _
    simp [verifyCandidate, hsingle, hki, cgtReply, hx]

/-- The independent Bernoulli weight of a sample. All coordinates are sampled
before the known positions are dropped. -/
def sampleMass (p : ℝ) (sample : BitStr n) : ℝ :=
  ∏ i, if sample i then p else 1 - p

/-- The sampler has total weight one. -/
theorem sampleMass_total (p : ℝ) :
    (∑ sample : BitStr n, sampleMass p sample) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun _ b => if b then p else 1 - p)
  rw [Fintype.piFinset_univ] at h
  simpa [Fintype.sum_bool, sampleMass] using h.symm

/-- Sample records that include the specified remaining mark and exclude the
other remaining marks. Unmarked coordinates are unrestricted. -/
def isolatingSamples (r : Finset (Fin n)) (i : Fin n) : Finset (BitStr n) :=
  Fintype.piFinset fun j => if j ∈ r then {decide (j = i)} else Finset.univ

/-- The isolated-hit mass for one remaining marked index follows from the
concrete independent sample space. -/
theorem isolated_sample_mass (r : Finset (Fin n)) (i : Fin n) (hi : i ∈ r) (p : ℝ) :
    (∑ sample ∈ isolatingSamples r i, sampleMass p sample) = p * (1 - p) ^ (r.card - 1) := by
  unfold isolatingSamples sampleMass
  rw [← Finset.prod_univ_sum (fun j : Fin n => if j ∈ r then {decide (j = i)} else Finset.univ)
    (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)]
  have hfactor (j : Fin n) :
      (∑ b ∈ (if j ∈ r then {decide (j = i)} else Finset.univ : Finset Bool),
        if b then p else 1 - p) = if j = i then p else if j ∈ r then 1 - p else 1 := by
    by_cases hji : j = i
    · subst j
      simp [hi]
    · by_cases hj : j ∈ r <;> simp [hji, hj]
  simp_rw [hfactor]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [ite_eq_left rfl]
  congr 1
  calc
    _ = ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, if j ∈ r then 1 - p else 1 := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    _ = _ := by
      rw [← Finset.prod_filter]
      have hset : ((Finset.univ : Finset (Fin n)).erase i).filter (fun j => j ∈ r) =
          r.erase i := by ext j; simp [and_comm]
      rw [hset, Finset.prod_const, Finset.card_erase_of_mem hi]

/-- An isolating sample selects the specified remaining mark and excludes each
other remaining mark. -/
theorem mem_isolatingSamples_iff (r : Finset (Fin n)) (i : Fin n) (sample : BitStr n) :
    sample ∈ isolatingSamples r i ↔ ∀ j ∈ r, sample j = true ↔ j = i := by
  rw [isolatingSamples, Fintype.mem_piFinset]
  constructor
  · intro h j hj
    have hh := h j
    rw [ite_eq_left hj, Finset.mem_singleton] at hh
    rw [hh, decide_eq_true_eq]
  · intro h j
    by_cases hj : j ∈ r
    · rw [ite_eq_left hj, Finset.mem_singleton]
      cases hs : sample j
      · have hn : j ≠ i := fun he => Bool.false_ne_true (hs.symm.trans ((h j hj).2 he))
        simp [hn]
      · simpa using (h j hj).1 hs
    · simp [hj]

/-- The certified progress events for distinct remaining marks cannot overlap. -/
theorem isolatingSamples_injective (r : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ r) {sample : BitStr n}
    (hmi : sample ∈ isolatingSamples r i) (hmj : sample ∈ isolatingSamples r j) : i = j :=
  ((mem_isolatingSamples_iff r j sample).mp hmj i hi).mp
    (((mem_isolatingSamples_iff r i sample).mp hmi i hi).mpr rfl)

/-- Verified progress probability, including both the random choice of mask and
the actual Born outcomes of the masked query and decoder. -/
def progressMass (x : BitStr n) (known : Finset (Fin n)) (p : ℝ) : ℝ :=
  ∑ sample : BitStr n, sampleMass p sample *
    MeasureProb (attemptState (cgtReply x) known sample)
      (Finset.univ.filter (fun y => (verifyCandidate (cgtReply x) known y).1 ≠ known))

/-- Every isolated mask is guaranteed to extend the known set. Summing these
disjoint events gives the progress bound for the actual verified attempt. -/
theorem progress_mass_lower (x : BitStr n) (known : Finset (Fin n)) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let r := remaining x known
    (r.card : ℝ) * (p * (1 - p) ^ (r.card - 1)) ≤ progressMass x known p := by
  let r := remaining x known
  have hm0 (sample : BitStr n) : 0 ≤ sampleMass p sample := by
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> linarith
  have hpoint (sample : BitStr n) :
      (∑ i ∈ r, if sample ∈ isolatingSamples r i then sampleMass p sample else 0) ≤
        sampleMass p sample *
          MeasureProb (attemptState (cgtReply x) known sample)
            (Finset.univ.filter (fun y => (verifyCandidate (cgtReply x) known y).1 ≠ known)) := by
    by_cases he : ∃ i ∈ r, sample ∈ isolatingSamples r i
    · obtain ⟨i, hi, hmi⟩ := he
      have hS := (mem_isolatingSamples_iff r i sample).mp hmi
      have h := isolated_attempt_adds x known sample i hi hS
      let z := embedOn x (maskSet known sample)
      have hn : i ∉ known := (Finset.mem_sdiff.mp hi).2
      have hnew : insert i known ≠ known := by
        intro heq
        exact hn (heq ▸ Finset.mem_insert_self i known)
      have hz : (verifyCandidate (cgtReply x) known z).1 ≠ known := by
        rw [h.2]
        exact hnew
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by
        have hnot : sample ∉ isolatingSamples r j :=
          fun hmj => hji (isolatingSamples_injective r hj hmj hmi)
        simp [hnot])]
      dsimp [z] at hz
      simp [hmi, h.1, MeasureProb, bornProb_ket, hz]
    · have hnot (i : Fin n) (hi : i ∈ r) : sample ∉ isolatingSamples r i :=
        fun hm => he ⟨i, hi, hm⟩
      rw [Finset.sum_eq_zero (fun i hi => by simp [hnot i hi])]
      exact mul_nonneg (hm0 sample) (measureProb_nonneg _ _)
  change (r.card : ℝ) * _ ≤ progressMass x known p
  calc
    _ = ∑ i ∈ r, ∑ sample ∈ isolatingSamples r i, sampleMass p sample := by
      rw [Finset.sum_congr rfl (fun i hi => isolated_sample_mass r i hi p)]
      simp only [Finset.sum_const, nsmul_eq_mul, r]
    _ = ∑ sample : BitStr n, ∑ i ∈ r,
        if sample ∈ isolatingSamples r i then sampleMass p sample else 0 := by
      calc
        _ = ∑ i ∈ r, ∑ sample : BitStr n,
            if sample ∈ isolatingSamples r i then sampleMass p sample else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          congr 1
          ext sample
          simp
        _ = _ := Finset.sum_comm
    _ ≤ progressMass x known p := Finset.sum_le_sum fun sample _ => hpoint sample

/-- With the paper's sampling rate `1/k` and at most `k` remaining marks, the
chance of verified progress is at least `|remaining| / (e k)`. -/
theorem progress_mass_source_rate (x : BitStr n) (known : Finset (Fin n)) (k : ℕ)
    (hk : 2 ≤ k) (hr : (remaining x known).card ≤ k) :
    ((remaining x known).card : ℝ) * (k : ℝ)⁻¹ * Real.exp (-1) ≤
      progressMass x known (k : ℝ)⁻¹ := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hp0 : 0 ≤ (k : ℝ)⁻¹ := by positivity
  have hp1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hkR
  have hpow : (1 - (k : ℝ)⁻¹) ^ (k - 1) ≤
      (1 - (k : ℝ)⁻¹) ^ ((remaining x known).card - 1) :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (by linarith) (Nat.sub_le_sub_right hr 1)
  calc
    _ ≤ ((remaining x known).card : ℝ) * (k : ℝ)⁻¹ *
        (1 - (k : ℝ)⁻¹) ^ ((remaining x known).card - 1) := by
      gcongr
      exact (one_sub_inv_pow_ge_exp_neg_one hk).trans hpow
    _ ≤ progressMass x known (k : ℝ)⁻¹ := by
      rw [mul_assoc]
      exact progress_mass_lower x known _ hp0 hp1

end Qatlib.Papers.WildcardSrch12.MainResults
