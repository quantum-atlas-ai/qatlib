/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushReflect
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Residual bounds that retain the index of the excited level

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

variable {P : Doublet n a} {Q : Doublet n b}

/-- Testing the defect on an equal-norm vector, reflected on the opposite state
when necessary, isolates the selected level even for an indefinite difference. -/
theorem Regular.barrier (h : Regular P) (hl : |L-P.val q| ≤ 0.002)
    (hf : dot n (P.vec q) f = 0) :
    ∃ g, dot n (P.vec q) g = 0 ∧ mass₁ n g = mass₁ n f ∧
      0.218*mass₁ n f ≤ mix n a g f-L*dot n g f := by
  obtain ⟨t,ht,he⟩ := h.sign hl
  let y := P.vec (!q)
  let u := away n y f
  let x := dot n y f
  have hu : ∀ p, dot n (P.vec p) u = 0 := P.remove hf
  have hr : u+x • y = f := sub_add_cancel _ _
  have hz : mass₁ n u = mass₁ n f-x^2 := away_mass (P.unit _) _
  obtain ⟨hm,hd,hc⟩ := (P.state (!q)).reflect (hu _) x t
  change mass₁ n (u+(t*x) • y) = _ at hm
  change dot n (u+(t*x) • y) (u+x • y) = _ at hd
  change mix n a (u+(t*x) • y) (u+x • y) = _ at hc
  rw [hr] at hd hc
  refine ⟨u+(t*x) • y,?_,?_,?_⟩
  · rw [dot_add,dot_scale,hu,show dot n (P.vec q) y = 0 from P.flip _,mul_zero,zero_add]
  · rw [hm,mul_pow,ht,hz,one_mul,sub_add_cancel]
  rw [hd,hc]
  have hh := P.above h.band (by linarith only [h.upper]) hu
  have hl' : 0.218+L ≤ 0.71 := by linarith only [(abs_le.mp hl).2,h.ceiling q]
  linarith only [hz,hh,mul_le_mul_of_nonneg_right he (sq_nonneg x),
    mul_le_mul_of_nonneg_right hl' (mass_nn n u)]

/-- For regular doublets each level displacement is bounded by the parameter change. -/
theorem Regular.close (h : Regular P) (h' : Regular Q) (q : Bool) :
    |Q.val q-P.val q| ≤ |b-a| := by
  have hm := P.transport Q h'.size h'.band h'.upper q
  rw [abs_sub_comm a b] at hm
  exact abs_sub_le_iff.mpr ⟨by linarith only [Q.transport P h.size h.band h.upper q],
    by linarith only [hm]⟩

/-- All differences within the band are uniformly small. -/
theorem band_diameter (ha : Band a) (hb : Band b) : |b-a| ≤ 0.000201 := by
  exact abs_le.mpr ⟨by linarith only [ha.2,hb.1],by linarith only [ha.1,hb.2]⟩

/-- The uniform probe norm needed on either member of a regular doublet. -/
theorem Regular.probe_bound (h : Regular P) (q : Bool) :
    mass₁ n (change n (P.vec q)) ≤ 0.75^2 :=
  low_probe h.size h.band (P.unit q) ((P.state q).energy.trans_le (h.ceiling q))

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
