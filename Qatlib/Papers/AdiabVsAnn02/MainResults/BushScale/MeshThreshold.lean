/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridData
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockLevels
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.PanelBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Converting integer certificates into physical spectral bounds
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace NumericBush

variable {x i j : ℕ} {e : ℤ} {v : Site 300 → ℝ}

/-- Physical time from a node numerator. -/
def moment (x : ℕ) := (x:ℝ)/base

/-- Physical energy from its integer threshold. -/
def threshold (e : ℤ) := (e:ℝ)/(2*base)

/-- Every legal scalar pivot index refers to precisely one root and layer. -/
theorem decode (hi : i < 602) : ∃ r : Site 300, BlockTest.index r = i := by
  refine ⟨(⟨i%2,by omega⟩,⟨i/2,by omega⟩),?_⟩
  simp only [BlockTest.index]
  omega

/-- Decode no negative pivots into a lower bound on the physical bottom. -/
theorem low (h : (zeroTest x e).Accepted)
    (hv : Ground (bushHLam 300 1 (moment x)) v) : threshold e ≤ bushMean v (moment x) :=
  BlockTest.low (C := zeroTest x e) (by decide : 0 < base) h (fun _ => rfl) hv

/-- A negative pivot implies a strict ground upper bound. -/
theorem high (hi : i < 602) (h : (oneTest x e i).Accepted)
    (hv : Ground (bushHLam 300 1 (moment x)) v) : bushMean v (moment x) < threshold e := by
  obtain ⟨r,hr⟩ := decode hi
  exact BlockTest.high (C := oneTest x e i) (r := r) (by decide : 0 < base) h (by simp [oneTest,hr]) hv

/-- A single possible negative pivot bounds the second level from below. -/
theorem next_low (hi : i < 602) (h : (oneTest x e i).Accepted)
    (hv : Ground (bushHLam 300 1 (moment x)) v) :
    threshold e ≤ bushMean v (moment x)+bushLamGapAt 300 1 (moment x) := by
  obtain ⟨r,hr⟩ := decode hi
  refine BlockTest.next_low (C := oneTest x e i) (r := r) (by decide : 0 < base) h ?_ hv
  intro j hj
  have he : BlockTest.index j ≠ i := fun hji => hj (BlockTest.index_injective (hji.trans hr.symm))
  simp [oneTest,he]

/-- A pair of distinct negative pivots bounds the second level from above. -/
theorem next_high (hi : i < 602) (hj : j < 602) (he : i ≠ j)
    (h : (twoTest x e i j).Accepted) (hv : Ground (bushHLam 300 1 (moment x)) v) :
    bushMean v (moment x)+bushLamGapAt 300 1 (moment x) < threshold e := by
  obtain ⟨r,hr⟩ := decode hi
  obtain ⟨t,ht⟩ := decode hj
  have hv' : r ≠ t := by rintro rfl;exact he (hr.symm.trans ht)
  exact BlockTest.next_high (C := twoTest x e i j) (by decide : 0 < base) h hv'
    (by simp [twoTest,hr]) (by simp [twoTest,ht]) hv

/-- A checked node has the two required physical lower bounds. -/
theorem lower {z : Node} (h : z.check = true) :
    LowerPair 300 (moment z.x) (threshold z.first) (threshold z.second) := by
  rw [Node.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun _ hv => ⟨low h.1.2 hv,next_low h.1.1 h.2 hv⟩

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
