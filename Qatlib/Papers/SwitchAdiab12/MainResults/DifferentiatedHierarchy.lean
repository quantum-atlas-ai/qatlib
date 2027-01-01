/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Hierarchy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Differentiating the exact expansion in the time variable

Taking the kth derivative of both identities in (II.2) of
[ElgartHagedorn2012SwitchAdiab] splits each new operator into terms of
lower combined order. The order of the two factors is preserved throughout.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Finset

private theorem product {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (F G : ℝ → B) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun r => F r * G r) s =
      ∑ l ∈ range (k + 1), k.choose l • (iteratedDeriv l F s * iteratedDeriv (k - l) G s) := by
  rw [iteratedDeriv_fun_mul ((contDiff_infty.mp hF k).contDiffAt)
    ((contDiff_infty.mp hG k).contDiffAt)]
  exact sum_congr rfl fun i _ => by rw [nsmul_eq_mul, mul_assoc]

/-- Differentiated idempotence of the formal expansion at coefficient order n
and derivative order k. The binomial coefficients split k among the two factors. -/
theorem differentiated_projection (n k : ℕ) (s : ℝ) :
    iteratedDeriv k (A.B n) s =
      ∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1),
        k.choose l • (iteratedDeriv l (A.B i) s * iteratedDeriv (k - l) (A.B (n - i)) s) := by
  have hi : A.B n = fun r => ∑ i ∈ range (n + 1), (A.B i r * A.B (n - i) r) :=
    funext (A.projection_equation n)
  conv_lhs => rw [hi]
  have ht (i : ℕ) (_ : i ∈ range (n + 1)) :
      ContDiffAt ℝ k (fun t => A.B i t * A.B (n - i) t) s :=
    (contDiff_infty.mp ((A.smooth_B i).mul (A.smooth_B (n - i))) k).contDiffAt
  rw [iteratedDeriv_fun_sum (f := fun i t => A.B i t * A.B (n - i) t) ht]
  refine sum_congr rfl fun i _ => ?_
  exact product _ _ (A.smooth_B i) (A.smooth_B (n - i)) k s

private theorem comm_formula {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (F G : ℝ → B) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun r => F r * G r - G r * F r) s =
      ∑ l ∈ range (k + 1), k.choose l •
        (iteratedDeriv l F s * iteratedDeriv (k - l) G s -
         iteratedDeriv (k - l) G s * iteratedDeriv l F s) := by
  have hfg : ContDiffAt ℝ k (fun r => F r * G r) s :=
    (contDiff_infty.mp (hF.mul hG) k).contDiffAt
  have hgf : ContDiffAt ℝ k (fun r => G r * F r) s :=
    (contDiff_infty.mp (hG.mul hF) k).contDiffAt
  rw [iteratedDeriv_fun_sub hfg hgf, product F G hF hG, product G F hG hF,
    ← sum_range_reflect (fun l => k.choose l •
      (iteratedDeriv l G s * iteratedDeriv (k - l) F s)) (k + 1), ← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hk := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [Nat.add_sub_cancel, Nat.choose_symm hk, Nat.sub_sub_self hk, smul_sub]

/-- The kth derivative of the commutator at order n equals the principal
commutator plus exactly the terms where H receives at least one derivative. -/
theorem differentiated_commutator (n k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun r => A.H r * A.B n r - A.B n r * A.H r) s =
      (∑ j ∈ range k, k.choose (j + 1) •
        (iteratedDeriv (j + 1) A.H s * iteratedDeriv (k - (j + 1)) (A.B n) s -
          iteratedDeriv (k - (j + 1)) (A.B n) s * iteratedDeriv (j + 1) A.H s)) +
      (A.H s * iteratedDeriv k (A.B n) s - iteratedDeriv k (A.B n) s * A.H s) := by
  rw [comm_formula A.H (A.B n) A.smooth (A.smooth_B n), sum_range_succ']
  simp only [Nat.choose_zero_right, iteratedDeriv_zero, Nat.sub_zero, one_smul]

/-- At positive coefficient order the differentiated commutator has exactly the
norm of the previous coefficient differentiated once more. -/
theorem target_norm (n k : ℕ) (s : ℝ) :
    ‖iteratedDeriv k (fun t => A.H t * A.B (n + 1) t - A.B (n + 1) t * A.H t) s‖ =
      ‖iteratedDeriv (k + 1) (A.B n) s‖ := by
  have he := funext (A.commutator n)
  rw [he, iteratedDeriv_fun_const_smul_field, norm_smul, Complex.norm_I, one_mul,
    iteratedDeriv_succ']

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
