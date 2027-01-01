/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Identity
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Upper
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Limit

@[expose] public section

/-!
# The certified four-place value in Section V

Combine the unscaled physical tree circuit with the kernel-checked
upper certificate on the full angle space and a feasible lower witness.
The displayed decimal is the nearest four-place value.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults


/-- Every real setting obeys the strict rounding threshold on (36). -/
theorem response_upper (β γ : Fin 2 → ℝ) : response β γ < 15119/20000 := by
  rw [Transfer.response_identity]
  exact Numeric.atAngles_upper _ _

/-- The attained 14-qubit optimum lies strictly between 0.7559 and 0.75595. -/
theorem optimum_interval : 7559/10000 < optimum ∧ optimum < 15119/20000 :=
  Numeric.enclosure Transfer.response_identity

/-- Rounding the physical tree optimum to four places gives 0.7559. -/
theorem rounded_optimum : ⌊10000 * optimum + 1/2⌋₊ = 7559 := by
  obtain ⟨hl,hu⟩ := optimum_interval
  apply (Nat.floor_eq_iff (by linarith : 0 ≤ 10000*optimum + 1/2)).2
  norm_num
  constructor <;> linarith

/-- On a bipartite cubic sequence with sublinear short cycle counts, the
actual approximation ratios themselves eventually round to 0.7559. -/
theorem rounded_bipartite {V : ℕ → Type}
    [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, (G n).LocallyFinite] [∀ n, Fintype (G n).edgeSet]
    (hd : ∀ n, (G n).IsRegularOfDegree 3) (hs : fewShort G)
    (hb : ∀ n, (G n).IsBipartite) :
    ∀ᶠ n in atTop, ⌊10000 * cutRatio (G n) + 1/2⌋₊ = 7559 := by
  have h := bipartite_limit G hd hs hb
  filter_upwards [h.eventually (lt_mem_nhds optimum_interval.1),
    h.eventually (gt_mem_nhds optimum_interval.2)] with n hl hu
  apply (Nat.floor_eq_iff (by linarith : 0 ≤ 10000 * cutRatio (G n) + 1/2)).2
  norm_num
  constructor <;> linarith

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
