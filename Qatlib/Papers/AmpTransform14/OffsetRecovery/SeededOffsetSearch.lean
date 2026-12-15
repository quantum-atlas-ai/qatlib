/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmpTransform.SuccessRatio.AmplifiedPeriodRecovery
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Logarithmic offset recovery from a marked seed

[Cornwell2014], Section 2.12.3, starts offset recovery at a known marked index and
tests a period proposed by the Fourier decoder. With the exact progression promise,
membership along this backwards ray is a threshold when the period is correct.
A bitwise search replaces the descent and charges at most `Nat.clog 2 M` membership
calls. The original three-point verifier still rejects every incorrect candidate.
Fresh amplified samples retain the source success lower bound and give a counted
retry procedure for both the period and the offset.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmpTransform.NoiseEnvelope
open Qatlib.Concepts.AmpTransform.ErrorStream
open Qatlib.Concepts.AmpTransform.SuccessRatio
open Qatlib.Concepts.HspRecovery.CfOrder
open scoped BigOperators

namespace Qatlib.Papers.AmpTransform14.OffsetRecovery

/-- Test a backwards multiple of `q` from `x`, charging a query only for positions in range. -/
def backwardsMembership {N : ℕ} (f : Fin N → Bool) (x : Fin N) (q r : ℕ) : Bool × ℕ :=
  if r * q ≤ x.val then
    (f ⟨x.val - r * q, (Nat.sub_le _ _).trans_lt x.isLt⟩, 1)
  else (false, 0)

/-- Query the next high bit of the threshold and continue with the remaining low bits. -/
def membershipThreshold (ask : ℕ → Bool × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, lo => (lo, 0)
  | k + 1, lo =>
      let mid := lo + 2 ^ k
      let answer := ask mid
      let next := membershipThreshold ask k (if answer.1 then mid else lo)
      (next.1, answer.2 + next.2)

/-- With at most one charged membership call per probe, the search uses at most its bit length. -/
theorem membership_threshold_cost (ask : ℕ → Bool × ℕ) (hc : ∀ r, (ask r).2 ≤ 1)
    (k lo : ℕ) : (membershipThreshold ask k lo).2 ≤ k := by
  induction k generalizing lo with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [membershipThreshold]
    exact Nat.add_le_add (hc _) (ih _) |>.trans_eq (by omega)

/-- A monotone threshold in `[lo, lo + 2^k)` is recovered exactly. -/
theorem membership_threshold_value (ask : ℕ → Bool × ℕ) (r : ℕ)
    (ht : ∀ t, (ask t).1 = true ↔ t ≤ r) (k lo : ℕ) (hl : lo ≤ r) (hu : r < lo + 2 ^ k) :
    (membershipThreshold ask k lo).1 = r := by
  induction k generalizing lo with
  | zero => simp only [membershipThreshold, pow_zero] at hu ⊢; omega
  | succ k ih =>
    rw [pow_succ] at hu
    by_cases hm : lo + 2 ^ k ≤ r
    · simp only [membershipThreshold, (ht _).mpr hm, ite_true]
      exact ih _ hm (by omega)
    · have hb : (ask (lo + 2 ^ k)).1 = false := Bool.eq_false_iff.mpr (mt (ht _).mp hm)
      simp only [membershipThreshold, hb, Bool.false_eq_true, ite_false]
      exact ih _ hl (by omega)

/-- The single backwards probe tests the true rank threshold under the exact progression promise. -/
theorem backwards_membership_threshold {N : ℕ} (f : Fin N → Bool) (s M P r : ℕ)
    (x : Fin N) (hx : x.val = s + r * P) (hr : r < M) (hP : 0 < P)
    (hf : AQMarkPromise f s M P) (t : ℕ) : (backwardsMembership f x P t).1 = true ↔ t ≤ r := by
  unfold backwardsMembership
  split
  · rename_i hpos
    dsimp only
    rw [hf, decide_eq_true_eq, aqProgressionSet, Finset.mem_filter]
    constructor
    · rintro ⟨_, u, _, hu⟩
      change x.val - t * P = s + u * P at hu
      have hadd := Nat.sub_add_cancel hpos
      have he : (u + t) * P = r * P := by rw [Nat.add_mul]; omega
      have hindex := Nat.eq_of_mul_eq_mul_right hP he
      omega
    · intro ht
      refine ⟨Finset.mem_univ _, r - t, Finset.mem_range.mpr (by omega), ?_⟩
      change x.val - t * P = s + (r - t) * P
      rw [hx, Nat.sub_mul]
      have hprod := Nat.mul_le_mul_right P ht
      omega
  · rename_i hneg
    have ht : ¬t ≤ r := by
      intro h
      exact hneg ((Nat.mul_le_mul_right P h).trans (by omega))
    simp [ht]

/-- Locate a proposed offset by logarithmic membership search, then verify it and the period. -/
def verifiedSeedOffset {N : ℕ} (f : Fin N → Bool) (x : Fin N) (M q : ℕ) :
    Option (ℕ × ℕ) × ℕ :=
  let search := membershipThreshold (backwardsMembership f x q) (Nat.clog 2 M) 0
  let offset := x.val - search.1 * q
  let checked := aqVerify f offset M q
  (if checked.1 then some (offset, q) else none, search.2 + checked.2)

/-- Any marked seed suffices for logarithmic offset recovery at the true period. Every
accepted result is exact, even when the proposed period is incorrect. -/
theorem verified_seed_offset_spec {N : ℕ} (f : Fin N → Bool) (s M P q : ℕ)
    (x : Fin N) (hx : f x = true) (hM : 2 ≤ M) (hP : 0 < P) (hb : s + (M - 1) * P < N)
    (hf : AQMarkPromise f s M P) :
    ((verifiedSeedOffset f x M q).1 = none ∨ (verifiedSeedOffset f x M q).1 = some (s, P)) ∧
      (q = P → (verifiedSeedOffset f x M q).1 = some (s, P)) ∧
      (verifiedSeedOffset f x M q).2 ≤ Nat.clog 2 M + 3 := by
  let k := Nat.clog 2 M
  let a := membershipThreshold (backwardsMembership f x q) k 0
  let s' := x.val - a.1 * q
  have hv := aqVerify_sound f s M P s' q hM hP hb hf
  have hc : a.2 ≤ k := membership_threshold_cost (backwardsMembership f x q)
    (fun t => by unfold backwardsMembership; split <;> simp) k 0
  change ((if (aqVerify f s' M q).1 then some (s', q) else none) = none ∨
      (if (aqVerify f s' M q).1 then some (s', q) else none) = some (s, P)) ∧
    (q = P → (if (aqVerify f s' M q).1 then some (s', q) else none) = some (s, P)) ∧
    a.2 + (aqVerify f s' M q).2 ≤ k + 3
  refine ⟨?_, ?_, Nat.add_le_add hc (aqVerify_cost f s' M q)⟩
  · by_cases hs : (aqVerify f s' M q).1 = true
    · obtain ⟨hoff, hq⟩ := hv.mp hs
      right
      rw [hs]
      change some (s', q) = some (s, P)
      rw [hoff, hq]
    · left
      simp [hs]
  · intro hq
    subst q
    have hx' : x ∈ aqProgressionSet N s M P := by rw [hf] at hx; exact of_decide_eq_true hx
    obtain ⟨r, hr, hxr⟩ := (Finset.mem_filter.mp hx').2
    have hrM : r < M := Finset.mem_range.mp hr
    have hcap : r < 0 + 2 ^ k := by
      simpa only [zero_add] using hrM.trans_le (Nat.le_pow_clog (by decide : 1 < 2) M)
    have ha : a.1 = r := membership_threshold_value (backwardsMembership f x P) r
      (backwards_membership_threshold f s M P r x hxr hrM hP hf) k 0 (Nat.zero_le _) hcap
    have hoff : s' = s := by dsimp only [s']; rw [ha, hxr, Nat.add_sub_cancel_right]
    rw [hv.mpr ⟨hoff, rfl⟩]
    change some (s', P) = some (s, P)
    rw [hoff]

/-- Decode the Fourier label and verify the period with a marked seed in place of an offset list. -/
def seededFourierAttempt {N : ℕ} (f : Fin N → Bool) (x : Fin N) (M B : ℕ) (y : Fin N) :
    Option (ℕ × ℕ) × ℕ :=
  match (cfRationalDecode B N y.val).1 with
  | none => (none, 0)
  | some c => verifiedSeedOffset f x M c.2

/-- The seeded decoder is sound, succeeds throughout the good Fourier window, and has
logarithmic membership overhead. -/
theorem seeded_fourier_attempt_spec {N : ℕ} (f : Fin N → Bool) (s M P B : ℕ) (x y : Fin N)
    (hx : f x = true) (hM : 2 ≤ M) (hP : 2 ≤ P) (hb : s + (M - 1) * P < N)
    (hPB : P ≤ B) (hsep : 2 * B ^ 2 < N) (hf : AQMarkPromise f s M P) :
    ((seededFourierAttempt f x M B y).1 = none ∨ (seededFourierAttempt f x M B y).1 = some (s, P)) ∧
      (y ∈ aqGoodWindow N P → (seededFourierAttempt f x M B y).1 = some (s, P)) ∧
      (seededFourierAttempt f x M B y).2 ≤ Nat.clog 2 M + 3 := by
  have hspec q := verified_seed_offset_spec f s M P q x hx hM (by omega) hb hf
  refine ⟨?_, ?_, ?_⟩
  · unfold seededFourierAttempt
    split
    · exact Or.inl rfl
    · exact (hspec _).1
  · intro hw
    obtain ⟨a, ha⟩ := aq_good_decode N P B y (by omega) hPB hsep hw
    simpa only [seededFourierAttempt, ha] using (hspec P).2.1 rfl
  · unfold seededFourierAttempt
    split
    · exact Nat.zero_le _
    · exact (hspec _).2.2

/-- Amplified Fourier retries with a supplied marked seed recover the unique offset and
period with the good-window success bound. Each attempt charges the amplified circuit's
rounds and at most `Nat.clog 2 M + 3` membership calls. -/
theorem seeded_amplified_recovery {N : ℕ} (hN : 0 < N) (f : Fin N → Bool) (x : Fin N)
    (s M P B R : ℕ) (hx : f x = true) (hM : 2 ≤ M) (hP : 2 ≤ P)
    (hb : s + (M - 1) * P < N) (hMN : 2 * M ≤ N) (hMP : M * P ≤ N)
    (hPB : P ≤ B) (hsep : 2 * B ^ 2 < N) (hf : AQMarkPromise f s M P) :
    let a := seededFourierAttempt f x M B
    let k := aqRounds N M
    let C := k + Nat.clog 2 M + 3
    let q := aqSuccessLower N M P
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin R → Fin N =>
      (aqRepeat a k (List.ofFn ω)).1 = some (s, P)), aqFreshMass N hN M s P ω) ≥ 1 - (1 - q) ^ R ∧
    (∀ ω : Fin R → Fin N, (aqRepeat a k (List.ofFn ω)).2 ≤ R * C) ∧
    (∑ ω : Fin R → Fin N, aqFreshMass N hN M s P ω * ((aqRepeat a k (List.ofFn ω)).2 : ℝ)) ≤
      (C : ℝ) / q := by
  dsimp only
  let a := seededFourierAttempt f x M B
  have spec y := seeded_fourier_attempt_spec f s M P B x y hx hM hP hb hPB hsep hf
  have hn := (amplified_progression_actual_circuit_and_counts N hN s M P
    (by omega) (by omega) hb (by omega)).2.2.1
  have hw : (∑ y, aqWeight N hN M s P y) = 1 := by
    simpa [MeasureProb, aqWeight] using! measureProb_univ hn
  have hq := (amplified_progression_actual_rational_window_mass N hN s M P B
    hM hP hb hMN hMP hPB hsep).1
  have hp := aq_attempt_mass_lower hN s M P B hM hP hb hMN hMP hPB hsep (s, P)
    (fun y => (a y).1) (fun y hy => (spec y).2.1 hy)
  have hr := aqRepeat_fresh_bounds (aqWeight N hN M s P) a (s, P) (aqRounds N M)
    (aqRounds N M + Nat.clog 2 M + 3) (aqSuccessLower N M P)
    (fun _ => bornProb_nonneg _ _) hw hq (fun y => (spec y).1)
    (fun y => by have hc := (spec y).2.2; change aqRounds N M + (seededFourierAttempt f x M B y).2 ≤ _; omega) hp R
  simpa only [aqFreshMass, aqProductMass, a] using! hr

end Qatlib.Papers.AmpTransform14.OffsetRecovery
