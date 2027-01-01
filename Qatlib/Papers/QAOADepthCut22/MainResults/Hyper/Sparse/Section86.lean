/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Benchmark
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.ClassicalInput

@[expose] public section

/-!
# The conditional conclusion of Section 8.6 from sparse classical geometry

For even q=k+1 at least four, reference 31 is used only at the sparse
Poisson law. The benchmark and its normalization are displayed separately.
No regular sampling conjecture, shared quantum randomness, or asymptotic
algorithm failure occurs among the hypotheses.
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
    (he : ∀ᶠ t : ℕ in atTop, endpointInput k t a (thresholdAt M P η t))

include ha hab hb hP hη hq hM hg he

/-- Under the two sparse geometric hypotheses, the optimized value of
Eq. (8.24) has a uniform relative gap. In particular the plotted ratio
cannot converge to one. The independent endpoint input explicitly
requires a decaying exceptional probability. -/
theorem section86 :
    (∀ p, best k p / Pq ≤ 1 - η/P) ∧
    ¬ Tendsto (fun p => best k p / Pq) atTop (𝓝 1) := by
  have hG : ∀ᶠ t : ℕ in atTop, Geometry k t (thresholdAt M P η t) := by
    filter_upwards [hg,he] with t hg he
    exact geometry_of_inputs ha hab hb hg he
  exact ⟨ratio_bound hP hq hM hG,depth_limit hP hη hq hM hG⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
