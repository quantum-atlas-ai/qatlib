/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First generator images of the fixed superposition
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- The first generator image of each initial packet. -/
def initialImage (i : Fin 3) (n : ℕ) :=
  includeTest (width n) (basis (width n) i (initial (pos n) (small n)))

/-- All three first generator images cost at most the same
constant times the fourth power of channel resolution. -/
theorem image_bound (i : Fin 3) (n : ℕ) : ‖initialImage i n‖ ≤ cap * resolution n^4 := by
  have h₁ := resolution_ge n
  have h := along_all (pos n) (small n) (s := 0)
    ⟨le_rfl,by linarith [clock_range.1]⟩ i
  rw [orbit_zero,show 2*speed/width n = 2*speed*resolution n^4 by
    simp [width,spacing,div_eq_mul_inv]] at h
  have he : ‖initialImage i n‖ = ‖basis (width n) i (initial (pos n) (small n))‖ :=
    UniformSpace.Completion.norm_coe _
  rw [he]
  unfold cap
  linarith only [h,(show 1 ≤ resolution n^4 from one_le_pow₀ h₁)]

/-- The first derivative of the full fixed input in each
generator direction is a well-defined Hilbert vector. -/
def derivativeState (i : Fin 3) : Space :=
  ⟨fun n => (amplitude n:ℂ) • initialImage i n,envelope _ (B := cap) fun n => by
    have hp := zero_lt_one.trans_le (resolution_ge n)
    have hc := zero_lt_one.trans_le cap_one
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (amplitude_range n).1.le]
    refine (mul_le_mul (amplitude_range n).2 (image_bound i n)
      (norm_nonneg _) (weight_pos n).le).trans_eq ?_
    unfold weight
    field_simp⟩

/-- Projection of this vector. -/
theorem derivative_eval (i : Fin 3) (n : ℕ) :
    derivativeState i n = (amplitude n:ℂ) • initialImage i n := rfl

/-- Along the exact evolution the two active directions have
opposite scalar slopes. The central direction has zero slope. -/
def shift (i : Fin 3) (t : ℝ) := (![t,-t,0] i : ℝ)

/-- Time dependence of the scalar shift is continuous. -/
theorem shift_continuous (i : Fin 3) : Continuous (shift i) := by
  fin_cases i
  · exact continuous_id
  · exact continuous_neg
  exact continuous_const

/-- The full velocity along the target orbit, obtained by
applying the fixed target to an affine vector-valued function. -/
def response (i : Fin 3) (s : ℝ) :=
  evolution s (derivativeState i + (((shift i s):ℂ)*Complex.I) • mixture)

/-- The physical norm of the response is continuous on the
whole time axis. -/
theorem norm_continuous (i : Fin 3) : Continuous (fun s => ‖response i s‖) := by
  simp only [response,LinearIsometryEquiv.norm_map]
  exact (continuous_const.add (((Complex.continuous_ofReal.comp (shift_continuous i)).mul
    continuous_const).smul continuous_const)).norm

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
