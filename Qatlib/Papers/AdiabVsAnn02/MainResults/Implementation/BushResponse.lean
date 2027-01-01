/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushQuotient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real response equation and its exact second divided difference

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable (P : Doublet n a) (Q : Doublet n b)

/-- The centered perturbation applied to the target state normalized on the base line. -/
def source (q : Bool) := change n (P.vec q)+(b-a) • change n (response P Q q)

variable {P Q}

/-- Rescaling the source to the original unit target column. -/
theorem Regular.source_eq (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    change n (Q.vec q) = dot n (P.vec q) (Q.vec q) • source P Q q := by
  calc
    _ = change n (dot n (P.vec q) (Q.vec q) • P.vec q +
        ((b-a)*dot n (P.vec q) (Q.vec q)) • response P Q q) :=
      congrArg (change n) (h.recover h' hne q)
    _ = _ := by rw [change_combo,source,smul_add,smul_smul,mul_comm (b-a)]

/-- Removing the overlap normalization has a uniformly small cost. -/
theorem Regular.source_bound (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    mass₁ n (source P Q q) ≤ 0.76^2 := by
  have ht := h'.probe_bound q
  rw [h.source_eq h' hne q,mass_scale] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (h.overlap h' q)
    (mass_nn n (source P Q q))]

/-- Exact finite-difference equation tested on an arbitrary column. -/
theorem Regular.solve (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) (f : ℕ → ℝ) :
    mix n a (response P Q q) f-(Q.val q-0.25*(b-a))*dot n (response P Q q) f =
      secant P Q q*dot n (P.vec q) f-dot n (source P Q q) f := by
  have hd := (Q.state q).drift a f
  have hc := h.source_eq h' hne q
  have hr := h.recover h' hne q
  have hm := congrArg (fun g => mix n a g f) hr
  have hv := congrArg (fun g => dot n g f) hr
  rw [add_mix,scale_mix,scale_mix,P.eval] at hm
  rw [add_dot,scale_dot,scale_dot] at hv
  rw [hm,hv,hc,scale_dot,secant_eq P Q q hne] at hd
  rw [secant_eq P Q q hne]
  apply mul_left_cancel₀ (h.divisor h' hne q)
  linarith only [hd]

/-- Testing on the base state eliminates the response from the left side. -/
theorem Regular.secant_source (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    secant P Q q = dot n (source P Q q) (P.vec q) := by
  have ht := h.solve h' hne q (P.vec q)
  rw [(P.state q).2,exchange n _ (P.vec q),response_orth,dot_self,P.unit] at ht
  linarith only [ht]

/-- A centered secant stays bounded by the source norm. -/
theorem Regular.secant_bound (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    |secant P Q q| ≤ 0.76 := by
  rw [h.secant_source h' hne q]
  simpa using dot_le (by norm_num : (0:ℝ) ≤ 0.76) zero_le_one (h.source_bound h' hne q)
    (by simpa using (P.unit q).le)

/-- Exact second-order expansion for a single ordered eigenvalue. -/
theorem Regular.expansion (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    Q.val q = P.val q+(b-a)*(0.25+tangent P q)+(b-a)^2*curvature P Q q := by
  have ht := secant_eq P Q q hne
  rw [h.secant_source h' hne q,source,add_dot,scale_dot,change_swap n (response P Q q)] at ht
  rw [curvature,tangent]
  linarith only [ht]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
