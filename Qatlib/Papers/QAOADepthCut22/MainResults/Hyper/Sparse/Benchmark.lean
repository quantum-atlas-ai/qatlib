/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Obstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalization of the sparse benchmark in Section 8.6

The benchmark convention in [31] uses P(q), with the dense comparison
in Eq. (2.8). Its role and the relation to the comparison constant Πq
are explicit inputs. The hypotheses below contain only scalar limits
and classical geometry in the signed Poisson model.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Topology Sampling

/-- The two conventions differ by the square root of two. -/
theorem conversion (k : ℕ) :
    Real.sqrt 2 * unitScale k = Real.sqrt ((k:ℝ)+1) := by
  rw [unitScale,← Real.sqrt_mul (by norm_num)]
  congr 1
  ring

variable {k : ℕ} {M : ℕ → ℝ} {P η : ℝ}

/-- Energy threshold of [31, Theorem 8.12], expressed on the sparse
degree sequence d=t⁴. -/
def thresholdAt (M : ℕ → ℝ) (P η : ℝ) (t : ℕ) := (1 - η/P) * M (t^4)

/-- Convert Eq. (2.8) of [31] to the normalized scale used by the
finite coefficient bound. -/
theorem classical_limit (η : ℝ)
    (hM : Tendsto (fun d : ℕ => M d / Real.sqrt d) atTop
      (𝓝 (P / Real.sqrt ((k:ℝ)+1)))) :
    Tendsto (fun t : ℕ => thresholdAt M P η t / (t:ℝ)^2) atTop
      (𝓝 ((1 - η/P) * (P / Real.sqrt 2) / unitScale k)) := by
  have hg : Tendsto (fun t : ℕ => t^4) atTop atTop := tendsto_pow_atTop (by decide : 4 ≠ 0)
  have he (t : ℕ) : Real.sqrt ((↑(t^4:ℕ)):ℝ) = (t:ℝ)^2 := by
    rw [Nat.cast_pow, show (t:ℝ)^4 = ((t:ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have h := (hM.comp hg).const_mul (1 - η/P)
  simp only [Function.comp_def,he] at h
  rw [show (1 - η/P) * (P / Real.sqrt 2) / unitScale k =
      (1 - η/P) * (P / Real.sqrt ((k:ℝ)+1)) by
        rw [mul_div_assoc,div_div,conversion]]
  simpa only [thresholdAt,mul_div_assoc] using h

variable [NeZero k] {Pq : ℝ}

/-- A uniform strict relative bound at every fixed depth. It is
conditional only on the sparse input in the displayed normalization. -/
theorem ratio_bound (hP : 0 < P) (hq : Pq = P / Real.sqrt 2)
    (hM : Tendsto (fun d : ℕ => M d / Real.sqrt d) atTop
      (𝓝 (P / Real.sqrt ((k:ℝ)+1))))
    (hG : ∀ᶠ t : ℕ in atTop, Geometry k t (thresholdAt M P η t)) (p : ℕ) :
    best k p / Pq ≤ 1 - η/P := by
  rw [hq]
  exact (div_le_iff₀ (by positivity)).mpr (optimized_bound (classical_limit η hM) hG p)

/-- The optimized ratio in Eq. (8.24) cannot converge to one under
the stated classical inputs. The intended application has even arity
k+1 at least four. -/
theorem depth_limit (hP : 0 < P) (hη : 0 < η) (hq : Pq = P / Real.sqrt 2)
    (hM : Tendsto (fun d : ℕ => M d / Real.sqrt d) atTop
      (𝓝 (P / Real.sqrt ((k:ℝ)+1))))
    (hG : ∀ᶠ t : ℕ in atTop, Geometry k t (thresholdAt M P η t)) :
    ¬ Tendsto (fun p => best k p / Pq) atTop (𝓝 1) := by
  intro h
  have hl : 1 - η/P < 1 := sub_lt_self _ (by positivity)
  obtain ⟨p,hp⟩ := (h.eventually (Ioi_mem_nhds hl)).exists
  exact (ratio_bound hP hq hM hG p).not_gt hp

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
