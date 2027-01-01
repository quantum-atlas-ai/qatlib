/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Crossing
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized orthogonal competitor for the physical gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}
variable {m : ℕ} {M : ℝ}

/-- A positive ground mode and a real orthogonal competitor at the gap. -/
structure Rival (n : ℕ) (s : ℝ) (X Y : Shape) : Prop where
  /-- Positive normalized ground eigenvector extended to the two sequences. -/
  band : Band n s X
  /-- The comparison vector is normalized on the physical sector. -/
  unit : (∑ z, (restrict n Y z)^2) = 1
  /-- Orthogonality in the physical sector. -/
  orthogonal : restrict n X ⬝ᵥ restrict n Y = 0
  /-- Equality with the actual ordered gap. -/
  gap : mean (restrict n Y) (bushHLam n 1 s)-energy n s X = bushLamGapAt n 1 s

/-- Choose a comparison pair in the physical spectrum. -/
theorem Regular.rival (h : Regular n s) : ∃ X Y, Rival n s X Y := by
  obtain ⟨x,y,hp,hg,he,hu,ho,hd⟩ := BushGap.pair n zero_lt_one h.time
  refine ⟨extend x,extend y,band_of_vector h hp hg he,?_,?_,?_⟩
  · rw [restrict_extend];exact hu
  · rw [restrict_extend,restrict_extend];exact ho
  rw [energy,restrict_extend,restrict_extend]
  exact hd

/-- Nonnegativity of the true gap. -/
theorem Rival.nonneg (h : Rival n s X Y) : 0 ≤ bushLamGapAt n 1 s := by
  rw [← h.gap]
  exact sub_nonneg.mpr (h.band.ground.2 _ h.unit)

/-- The ratio of the competitor to the positive ground profile. -/
def quotient (X Y : Shape) (b : Fin 2) (p : ℕ) := Y b p/X b p

/-- A single physical edge can consume at most the total transformed energy. -/
theorem Rival.edge (h : Rival n s X Y) (a b : Site n) :
    -(bushHLam n 1 s a b)*restrict n X a*restrict n X b*
      (quotient X Y a.1 a.2-quotient X Y b.1 b.2)^2 ≤ 2*bushLamGapAt n 1 s := by
  have he := edge_form (bushHLam_isHermitian n 1 s) (off_sign n zero_le_one h.band.path.time.2.le)
    (fun z => show 0 < restrict n X z from h.band.pos _ _) h.band.eigen h.unit a b
  rw [h.gap] at he
  exact he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
