/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.GaugeRate
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Benchmark

@[expose] public section

/-!
# Optimized depth obstruction from the sparse coupled gap alone

The probabilistic input is the signed sparse coupled overlap gap in
reference 31. Endpoint separation follows from gauge symmetry. The
classical benchmark and its conversion to the normalization in the
paper are explicit scalar hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Topology Sampling

variable {k : ℕ} [NeZero k] {a b P η Pq : ℝ} {M : ℕ → ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hP : 0 < P) (hη : 0 < η)
    (hq : Pq = P / Real.sqrt 2)
    (hM : Tendsto (fun d : ℕ => M d / Real.sqrt d) atTop
      (𝓝 (P / Real.sqrt ((k:ℝ)+1))))
    (hg : ∀ᶠ t : ℕ in atTop, gapInput k t a b (thresholdAt M P η t))

include ha hab hb hP hη hq hM hg

/-- For even q=k+1 at least four, the sparse signed coupled gap and
the classical benchmark limit suffice for a depth-independent relative
loss. This implication does not require the regular-model conjecture
or the independent endpoint estimate of reference 31. -/
theorem signed_gap :
    (∀ p, best k p / Pq ≤ 1 - η/P) ∧
    ¬ Tendsto (fun p => best k p / Pq) atTop (𝓝 1) := by
  have hG : ∀ᶠ t : ℕ in atTop, Geometry k t (thresholdAt M P η t) := by
    filter_upwards [hg] with t hg
    exact geometry_of_gap ha hab hb hg
  exact ⟨ratio_bound hP hq hM hG,depth_limit hP hη hq hM hG⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
