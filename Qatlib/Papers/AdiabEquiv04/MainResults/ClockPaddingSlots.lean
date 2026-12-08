/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingInput

@[expose] public section

/-!
# The padded compiler preserves the occupied wire slots

In [AharonovEtAl2007Adiabatic], Lemma 3.10, adding identity gates uses
existing wires. In the first-occurrence normalization, the additional
wire fields can enlarge the allocated register, but do not move any
used slot or introduce a new used wire address.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- Appending keys after a present key leaves its first-occurrence address unchanged. -/
theorem rank_append_present (x : Key) (old extra : List Key) (hx : x ∈ old) :
    (scan x (old ++ extra)).1 = (scan x old).1 := by
  simp only [scan_rank, List.idxOf_append_of_mem hx]

/-- Gates whose wire pairs already occur preserve the old normalized
pair list and use the same old slots in the appended positions. -/
theorem normalize_append_existing (old extra : List WirePair)
    (hExtra : ∀ g ∈ extra, g ∈ old) :
    (normalize (old ++ extra)).2 = (normalize old).2 ++
      extra.map (fun g => ((scan g.1 (fields old)).1, (scan g.2 (fields old)).1)) := by
  rw [show (normalize old).2 =
      old.map (fun g => ((scan g.1 (fields old)).1, (scan g.2 (fields old)).1)) from rfl, ← List.map_append]
  change ((old ++ extra).map fun g =>
      ((scan g.1 (fields (old ++ extra))).1, (scan g.2 (fields (old ++ extra))).1)) =
    ((old ++ extra).map fun g => ((scan g.1 (fields old)).1, (scan g.2 (fields old)).1))
  apply List.map_congr_left
  intro g hg
  have h : g ∈ old := (List.mem_append.mp hg).elim id (hExtra g)
  have h₁ : g.1 ∈ fields old := List.mem_flatMap.mpr ⟨g, h, by simp⟩
  have h₂ : g.2 ∈ fields old := List.mem_flatMap.mpr ⟨g, h, by simp⟩
  rw [show fields (old ++ extra) = fields old ++ fields extra from by simp [fields, List.flatMap_append],
    rank_append_present _ _ _ h₁, rank_append_present _ _ _ h₂]

namespace ClockFrame.SourceCircuit

/-- Normalizing the padded input keeps every original normalized pair
and only repeats the two occupied slots of the first gate. -/
theorem padded_normalized_pairs {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q)
    (identity : Fin g) :
    let occupied := ((scan c.firstPair.1 (fields c.keys)).1, (scan c.firstPair.2 (fields c.keys)).1)
    (normalize (c.padded q hq identity).keys).2 =
      (normalize c.keys).2 ++ List.replicate (c.paddedLength q - c.length) occupied := by
  intro occupied
  rw [c.padded_keys q hq identity, normalize_append_existing]
  · simp [occupied]
  · intro pair hp
    have h : pair = c.firstPair := (List.mem_replicate.mp hp).2
    subst pair
    unfold keys gateKeys firstPair
    exact List.mem_ofFn.mpr ⟨⟨0, by have := c.two_le; omega⟩, rfl⟩

end ClockFrame.SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
