module

import Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger

/-!
# Two successive bit-flip operations on the charged qubit
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.BatteryBitFlip

open Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger

/-- The physical bit-flip map at no-flip probability one quarter need not decrease work. -/
theorem source_nonmonotone :
    diagonalWork (bitFlip (1 / 4) (populations 1 0)) <
      diagonalWork (bitFlip (1 / 4) (bitFlip (1 / 4) (populations 1 0))) := by
  obtain ⟨first, second⟩ := second_bit_flip_recovers_work
  rw [second, first]
  norm_num

end QatlibTests.BatteryBitFlip
