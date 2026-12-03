module

public import Qatlib.Papers.TwoModeCat14.MainResults.HardCoherenceMask

/-! Ordinary consumer for the finite quadratic-form obstruction in Oudot et al. -/

set_option autoImplicit false

namespace QatlibTests.TwoModeHardMask

open Qatlib.Papers.TwoModeCat14.MainResults
open scoped Matrix

/-- Reproduces the negative form from the hard mask sampled at three actual box centers. -/
public theorem sampled_cutoff_is_negative {ε : ℝ} (hε : 0 < ε) :
    star maskWitness ⬝ᵥ
      (fun i j => hardMask ε (boxCenter ε i, 0) (boxCenter ε j, 0)) *ᵥ maskWitness = -1 := by
  have hBox (i : Fin 3) : InCutoffBox ε i (boxCenter ε i, 0) := by
    have hWidth : 0 < ε / 16 := by positivity
    simpa [InCutoffBox] using hWidth
  have hEntries :
      (fun i j => hardMask ε (boxCenter ε i, 0) (boxCenter ε j, 0)) = boxMaskMatrix := by
    funext i j
    exact hard_mask_eq_box_matrix hε i j (hBox i) (hBox j)
  rw [hEntries, mask_quadratic_form]

end QatlibTests.TwoModeHardMask
