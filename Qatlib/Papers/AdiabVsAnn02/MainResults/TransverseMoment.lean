/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Longitudinal
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The second transverse moment in Eq. (22b)

The spin equation determines the second moment from the two
longitudinal moments away from the poles. Continuity supplies the
same formula at every pole, including both computational basis states.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Finset Matrix Real

private theorem mean_square {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (A : Matrix ι ι ℝ) (ha : A.IsHermitian) :
    mean v (A^2) = ∑ i, ((A *ᵥ v) i)^2 := by
  have ht : Aᵀ = A := by ext i j; simpa using ha.apply i j
  change v ⬝ᵥ (A^2 *ᵥ v) = _
  rw [pow_two,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,ht]
  simp only [dotProduct,sq]

private theorem away (n : ℕ) {θ : ℝ} (h : sin θ ≠ 0) :
    mean (state n θ) ((spinSx n)^2) = ((n:ℝ)/2*sin θ)^2 + n/4*cos θ^2 := by
  let v := state n θ
  have he (i : Fin (n+1)) :
      sin θ * (spinSx n *ᵥ v) i = (n:ℝ)/2 * v i - cos θ * (spinZ n *ᵥ v) i := by
    apply eq_sub_of_add_eq
    simpa only [add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      using congrFun (polarization n θ) i
  have hx (i : Fin (n+1)) : sin θ ^ 2 * ((spinSx n *ᵥ v) i)^2 =
      ((n:ℝ)/2)^2 * (v i)^2 - n*cos θ * (v i * (spinZ n *ᵥ v) i) +
        cos θ^2 * ((spinZ n *ᵥ v) i)^2 := by
    rw [← mul_pow,he]
    ring
  have hz : (spinZ n).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases hij : i = j
    · simp [spinZ,hij]
    · simp [spinZ,hij,Ne.symm hij]
  apply mul_left_cancel₀ (pow_ne_zero 2 h)
  rw [mean_square _ _ (spinSx_isHermitian n),mul_sum]
  dsimp [v] at hx
  simp only [hx,sum_add_distrib,sum_sub_distrib,← mul_sum,normalized,← mean_square _ _ hz]
  rw [← mean, longitudinal,longitudinal_square,mul_pow ((n:ℝ)/2) (sin θ),
    show sin θ^2 = 1-cos θ^2 by linarith [sin_sq_add_cos_sq θ]]
  ring

/-- The finite correction in Eq. (22b) is exactly n cos²(θ)/4. -/
theorem transverse_square (n : ℕ) (θ : ℝ) :
    mean (state n θ) ((spinSx n)^2) = ((n:ℝ)/2*sin θ)^2 + n/4*cos θ^2 := by
  let f := fun x => mean (state n x) ((spinSx n)^2)
  let g := fun x => ((n:ℝ)/2*sin x)^2 + n/4*cos x^2
  have hf : Continuous f := by unfold f mean mulVec dotProduct state amplitude; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hc : Set.Countable {x : ℝ | sin x = 0} :=
    (Set.countable_range fun k : ℤ => (k:ℝ)*π).mono fun _ h => sin_eq_zero_iff.mp h
  have hd : Dense {x : ℝ | sin x ≠ 0} := hc.dense_compl ℝ
  have hfg : Set.EqOn f g {x : ℝ | sin x ≠ 0} := fun _ h => away n h
  exact hfg.closure hf hg (hd θ)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
