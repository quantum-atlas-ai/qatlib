/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Ground
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Absolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact ground-state moments at the single spike

Testing the shifted equation against the linear mode and its absolute
value fixes two projections. Both tests keep the finite wall rather
than imposing a Dirichlet condition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset

/-- Binomial pairing at the fixed resonant parameter. -/
def pairing (m : ℕ) (f g : ℕ → ℝ) :=
  average (4*m) (1/4) (fun w => f w*g w)

/-- Comparison generator minus the first nonzero spectral level. -/
def residual (m : ℕ) (f : ℕ → ℝ) (w : ℕ) := generator (4*m) (1/4) f w - f w

private theorem symmetry (m : ℕ) (f g : ℕ → ℝ) :
    pairing m (residual m f) g = pairing m (residual m g) f := by
  have he (x y : ℕ → ℝ) : pairing m (residual m x) y =
      average (4*m) (1/4) (fun w => y w * generator (4*m) (1/4) x w) -
      pairing m x y := by
    simp only [pairing,residual,average,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,he,swap]
  simp only [pairing,mul_comm]

private theorem delta (m : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    pairing m (fun w => if w=m then c else 0) g = atom m (1/4)*c*g m := by
  simp only [pairing,atom,average,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',
    ite_eq_left (mem_range.mpr (show m < 4*m+1 by omega))]
  ring

variable {m : ℕ} {f : ℕ → ℝ} {z : ℝ}

private theorem rank (h : Equation m z f) (g : ℕ → ℝ) :
    pairing m (residual m g) f =
      -z * pairing m f g - atom m (1/4) * (3*m/2*f m) * g m := by
  rw [symmetry,← delta]
  simp only [pairing,average,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [residual,h i (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

/-- The positive gap forces exact orthogonality to the linear eigenmode. -/
theorem orthogonal (h : Equation m z f) (hz : 0 < z) :
    pairing m f (mode m) = 0 := by
  have hh (w : ℕ) : residual m (mode m) w = 0 := by
    have eq : generator (4*m) (1/4) (mode m) w =
        generator (4*m) (1/4) (fun k => (k:ℝ)) w := by
      simp only [generator,mode,sub_sub_sub_cancel_right]
    rw [residual,eq,linear,mode]
    push_cast
    ring
  have he := rank h (mode m)
  have hi : pairing m (residual m (mode m)) f = 0 := by simp [pairing,average,hh]
  rw [hi,show mode m m = 0 by simp [mode],mul_zero,sub_zero,neg_mul] at he
  exact (mul_eq_zero.mp (by linarith only [he] : z*pairing m f (mode m) = 0)).resolve_left hz.ne'

/-- At resonance the residual of the absolute displacement is supported
only on the spike. -/
theorem kink (hm : 0 < m) :
    residual m (tent m) = fun w => if w=m then -(3*m/2:ℝ) else 0 := by
  funext w
  rw [residual,defect hm,bend,shift]
  split
  · ring
  · split <;> ring

/-- Exact identity coupling the scaled gap to the overlap with the tent. -/
theorem tent_moment (hm : 0 < m) (h : Equation m z f) :
    z * pairing m f (tent m) = atom m (1/4) * (3*m/2) * f m := by
  have he := rank h (tent m)
  rw [kink hm,delta,show tent m m = 0 by simp [tent]] at he
  linarith only [he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
