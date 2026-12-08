module

public import Qatlib.Papers.KokaewNeuSh24.SnapshotSigns
public import Qatlib.Papers.KokaewNeuSh24.RecordWeights
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the signed snapshot and observed-support weights
-/

public section

set_option autoImplicit false

namespace QatlibTests.Papers.KokaewNeuSh24

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Papers.KokaewNeuSh24

/-- The two actual matrices disagree at the unmeasured computational basis ket. -/
theorem phase_does_not_restore_sign :
    PauliShadow true 2 1 1 = -1 ∧ SnapshotSigns.phasedSum 1 1 = 1 :=
  ⟨SnapshotSigns.orthogonal_signed, SnapshotSigns.orthogonal_phased⟩

/-- For the three-shot experiment the mean empirical and shadow weights differ. -/
theorem record_weights_differ :
    RecordWeights.mean (fun tape => RecordWeights.empiricalProbability tape 4) ≠
      RecordWeights.mean (fun tape => RecordWeights.shadowProbability tape 4) := by
  rw [RecordWeights.mean_empirical_z, RecordWeights.mean_shadow_z]
  norm_num

end QatlibTests.Papers.KokaewNeuSh24
