/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QRelatedKey13.MainResults.HidingFunction.SourceHidingFunction

@[expose] public section

/-!
# Transcript separation across XOR pairs

Section 3 of [Rötteler and Steinwandt (2013)](https://arxiv.org/pdf/1306.2301v2)
compares an unordered pair made up of
the transcripts at two keys differing by a fixed XOR mask. The precise
condition is separation of these XOR pairs by their transcript encodings.
Different pairs may share individual transcripts. Uniqueness of the transcript
at the target key alone does not imply the required condition, even if each
key acts by a permutation and each XOR pair has two distinct transcripts.
-/

set_option autoImplicit false

open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Papers.QRelatedKey13.MainResults.SourceModel
open Qatlib.Papers.QRelatedKey13.MainResults.HidingFunction

namespace Qatlib.Papers.QRelatedKey13.MainResults.HidingFunction

/-- Two sorted pairs agree exactly when their inputs agree in one of the two orientations. -/
theorem unordered_pair_encode_eq_iff {N : ℕ} {a b c d : BooleanVec N} :
    unorderedPairEncode a b = unorderedPairEncode c d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    unfold unorderedPairEncode at h
    split_ifs at h <;> injection h with h₁ h₂
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₂, h₁⟩
    · exact Or.inl ⟨h₂, h₁⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact unorderedPairEncode_comm _ _

/-- A transcript pair can repeat only within its own XOR coset. The condition is stated on
the individual transcripts and applies whether or not a given pair collapses to one value. -/
def separatesCipherPairs {k r n : ℕ} (E : CipherTuple k r n)
    (m : BooleanVec (r*n)) (s : BooleanVec k) : Prop :=
  ∀ x y,
    (E x m = E y m ∧ E (x+s) m = E (y+s) m) ∨
      (E x m = E (y+s) m ∧ E (x+s) m = E y m) → x = y ∨ x = y+s

/-- Pair separation characterizes the full collision premise of the reduction. -/
theorem separates_cipher_pairs_iff {k r n : ℕ} (E : CipherTuple k r n)
    (m : BooleanVec (r*n)) (s : BooleanVec k) :
    separatesCipherPairs E m s ↔ BooleanSimonPromise (encodedRelatedKeyHidingFunction E m s) s := by
  constructor
  · intro hp x y
    constructor
    · intro h
      exact hp x y (unordered_pair_encode_eq_iff.mp h)
    · rintro (rfl | h)
      · rfl
      · subst x
        apply unordered_pair_encode_eq_iff.mpr
        right
        refine ⟨rfl, ?_⟩
        rw [add_assoc, add_self_booleanVec, add_zero]
  · intro hp x y h
    exact (hp x y).mp (unordered_pair_encode_eq_iff.mpr h)

/-- It suffices for individual transcript collisions to stay in the same XOR coset.
This permits repeated transcripts within any coset. -/
theorem separates_cipher_pairs_of_transcript_collision {k r n : ℕ} (E : CipherTuple k r n)
    (m : BooleanVec (r*n)) (s : BooleanVec k)
    (hc : ∀ x y, E x m = E y m → x = y ∨ x = y+s) : separatesCipherPairs E m s := by
  intro x y h
  rcases h with h | h
  · exact hc _ _ h.1
  · rcases hc _ _ h.1 with hxy | hxy
    · exact Or.inr hxy
    · rw [add_assoc, add_self_booleanVec, add_zero] at hxy
      exact Or.inl hxy

private def toyKey (j : Fin 3) : BooleanVec 3 := fun i => if i = j then 1 else 0

private def toyTranscriptMask (K : BooleanVec 3) : BooleanVec 6 := fun i =>
  if i.val % 3 = 0 then K 0 else if i.val % 3 = 1 ∧ K = toyKey 0 then 1 else 0

private def toyCipher : CipherTuple 3 2 3 := fun K m => m + toyTranscriptMask K

/-- Even two blocks of permutation-cipher transcripts can identify the target key uniquely and
distinguish the keys within each XOR pair, yet have equal signatures across different pairs. -/
theorem unique_target_transcript_insufficient :
    ∃ (E : CipherTuple 3 2 3) (m : BooleanVec 6) (s : BooleanVec 3),
      s ≠ 0 ∧ (∀ K, Function.Bijective (E K)) ∧
      (∀ K, E K m = E s m ↔ K = s) ∧ (∀ K, E K m ≠ E (K+s) m) ∧
      ¬ BooleanSimonPromise (encodedRelatedKeyHidingFunction E m s) s := by
  refine ⟨toyCipher, 0, toyKey 0, by decide, ?_, by decide, by decide, ?_⟩
  · intro K
    exact (Equiv.addRight (toyTranscriptMask K)).bijective
  · intro h
    have hc : encodedRelatedKeyHidingFunction toyCipher 0 (toyKey 0) (toyKey 1) =
        encodedRelatedKeyHidingFunction toyCipher 0 (toyKey 0) (toyKey 2) := by
      apply unordered_pair_encode_eq_iff.mpr
      exact Or.inl ⟨by decide, by decide⟩
    have hxy : ¬(toyKey 1 = toyKey 2 ∨ toyKey 1 = toyKey 2 + toyKey 0) := by decide
    exact hxy ((h _ _).mp hc)

end Qatlib.Papers.QRelatedKey13.MainResults.HidingFunction
