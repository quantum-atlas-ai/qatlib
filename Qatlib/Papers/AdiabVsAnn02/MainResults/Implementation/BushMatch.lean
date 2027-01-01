/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushThird
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common direction for two ordered Rayleigh comparisons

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

/-- The entire plane has a diagonal Rayleigh form in the ordered basis. -/
theorem Doublet.span (x y : ℝ) :
    mass₁ n (x • P.vec false+y • P.vec true) = x^2+y^2 ∧
      bench n a (x • P.vec false+y • P.vec true) = x^2*P.val false+y^2*P.val true := by
  have hz : ∀ q, dot n (P.vec q) (0 : ℕ → ℝ) = 0 := by simp [dot]
  simpa using And.intro (P.three_mass hz x y 0) (P.three_energy hz x y 0)

/-- A normalized linear combination realizes an upper test for both choices of level. -/
theorem Doublet.test (hm : Mode q x y) :
    mass₁ n (x • P.vec false+y • P.vec true) = 1 ∧
      bench n a (x • P.vec false+y • P.vec true) ≤ P.val q := by
  obtain ⟨hu,hv⟩ := P.span x y
  refine ⟨hu.trans hm.1,hv.trans_le ?_⟩
  cases q with
  | false =>
    have hy := hm.2 rfl
    have hx : x^2 = 1 := by simpa [hy] using hm.1
    simp [hx,hy]
  | true =>
    linarith only [congrArg (· * P.val true) hm.1,
      mul_le_mul_of_nonneg_left P.ordered (sq_nonneg x)]

/-- At either level one direction is simultaneously admissible for a lower
test at a and an upper test at b. -/
theorem Doublet.common (q : Bool) : ∃ f, mass₁ n f = 1 ∧
    P.val q ≤ bench n a f ∧ bench n b f ≤ Q.val q := by
  cases q with
  | false =>
    exact ⟨Q.vec false,Q.unit _,P.lower _ _ (Q.unit _) (by simp),(Q.state _).energy.le⟩
  | true =>
    obtain ⟨x,y,hm,he⟩ :=
      plane (dot n (P.vec false) (Q.vec false)) (dot n (P.vec false) (Q.vec true))
    obtain ⟨hu,hv⟩ := Q.test hm
    refine ⟨_,hu,P.lower _ _ hu ?_,hv⟩
    intro _
    rw [dot_add,dot_scale,dot_scale,he]

/-- The centered observable is uniformly bounded on every sufficiently low test. -/
theorem low_probe (hn : 1 ≤ n) (ha : Band a) (hf : mass₁ n f = 1)
    (he : bench n a f ≤ 0.49) : mass₁ n (change n f) ≤ 0.75^2 := by
  have ht := change_bound hn ha f
  rw [hf] at ht
  linarith only [ht,he]

/-- On the compact band both eigenvalues are locally Lipschitz with unit constant. -/
theorem Doublet.transport (hn : 1 ≤ n) (hb : Band b) (hu : Q.val true ≤ 0.49) (q : Bool) :
    P.val q ≤ Q.val q+|a-b| := by
  obtain ⟨f,hf,h₁,h₂⟩ := P.common Q q
  have hq : Q.val q ≤ Q.val true := by cases q; exact Q.ordered; exact le_rfl
  have hp := low_probe hn hb hf (h₂.trans (hq.trans hu))
  have hd : |dot n (change n f) f| ≤ 0.75 := by
    simpa using dot_le (by norm_num : (0:ℝ) ≤ 0.75) zero_le_one hp (by simpa using hf.le)
  have hs : |dot n (change n f) f+0.25| ≤ 1 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hd
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
  have ht := mix_shift n b a f f
  rw [mix_self,mix_self,dot_self,hf,mul_one] at ht
  have hw : (a-b)*(dot n (change n f) f+0.25) ≤ |a-b| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hs
  linarith only [ht,h₁,h₂,hw]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
