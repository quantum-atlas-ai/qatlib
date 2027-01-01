/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.GridData
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.PanelBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From exact rational tests to lower pairs and upper thresholds
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

variable {n : ℕ}

open Matrix Finset Coherent Tunneling

namespace NumericTriple

variable {x i j : ℕ} {e : ℤ} {v : Fin 101 → ℝ}

/-- Interpolation time of a mesh node. -/
def moment (x : ℕ) := (x:ℝ)/base

/-- Physical energy of a certified integer shift. -/
def threshold (e : ℤ) := (e:ℝ)/(2*base)

/-- A node with positive pivots bounds the first level from below. -/
theorem low (h : (zeroTest x e).Accepted)
    (hv : Ground (symH 3 100 (moment x)) v) : threshold e ≤ cubicMean v (moment x) :=
  Cert.low (zeroTest x e) (by decide : 0 < base) h (fun _ => rfl) hv

/-- A negative pivot gives a strict upper bound on the first level. -/
theorem high (hi : i < 101) (h : (oneTest x e i).Accepted)
    (hv : Ground (symH 3 100 (moment x)) v) : cubicMean v (moment x) < threshold e :=
  Cert.one (oneTest x e i) (by decide : 0 < base) h ⟨i,hi⟩ (by simp [oneTest]) hv

/-- A single negative pivot gives a lower bound on the second level. -/
theorem next_low (hi : i < 101) (h : (oneTest x e i).Accepted)
    (hv : Ground (symH 3 100 (moment x)) v) :
    threshold e ≤ cubicMean v (moment x)+symGapAt 3 100 (moment x) := by
  refine Cert.next_lower (oneTest x e i) (by decide : 0 < base) h (by decide) ⟨i,hi⟩ ?_ hv
  exact fun j hj => by simp [oneTest,show j.val ≠ i from fun e => hj (Fin.ext e)]

/-- Two distinct negative pivots give a strict upper bound on the second level. -/
theorem next_high (hi : i < 101) (hj : j < 101) (he : i ≠ j)
    (h : (twoTest x e i j).Accepted) (hv : Ground (symH 3 100 (moment x)) v) :
    cubicMean v (moment x)+symGapAt 3 100 (moment x) < threshold e :=
  Cert.two (twoTest x e i j) (by decide : 0 < base) h (by decide) (r := ⟨i,hi⟩)
    (s := ⟨j,hj⟩) (fun h => he (congrArg Fin.val h)) (by simp [twoTest]) (by simp [twoTest]) hv

/-- Both endpoint lower bounds follow from the node checker. -/
theorem lower {z : Node} (h : z.check = true) :
    LowerPair 100 (moment z.x) (threshold z.first) (threshold z.second) := by
  rw [Node.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun _ hv => ⟨low h.1.2 hv,next_low h.1.1 h.2 hv⟩

end NumericTriple

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
