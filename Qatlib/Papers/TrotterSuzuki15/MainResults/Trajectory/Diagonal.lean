/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Canonical
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact infinite harmonic evolution in the number basis
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- Source phase for energy j + 1/2 in number coordinates. -/
def phase (t : ℝ) (j : ℕ) : ℂ := Complex.exp ((t:ℂ)*(-Complex.I*((j:ℂ)+1/2)))

/-- Real physical time gives a phase of modulus one. -/
theorem phase_norm (t : ℝ) (j : ℕ) : ‖phase t j‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp

/-- Composition adds times at each number level. -/
theorem phase_add (s t : ℝ) (j : ℕ) : phase (s+t) j = phase s j * phase t j := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

/-- Number-basis evolution with the source energy on every level. -/
def diagonalFlow (t : ℝ) (v : State) : State :=
  ⟨fun i => phase t i * v i,(lp.memℓp v).mono' (fun i => by
    rw [norm_mul,phase_norm,one_mul])⟩

/-- The phase action is exact on every coordinate. -/
theorem diagonal_apply (t : ℝ) (v : State) (i : ℕ) :
    diagonalFlow t v i = phase t i * v i := rfl

/-- The exact oscillator evolution preserves low support. -/
theorem Low.diagonal {m : ℕ} {v : State} (h : Low m v) (t : ℝ) :
    Low m (diagonalFlow t v) := by
  intro i hi
  rw [diagonal_apply,h i hi,mul_zero]

/-- The exact oscillator evolution preserves the physical norm. -/
theorem diagonal_norm (t : ℝ) (v : State) : ‖diagonalFlow t v‖ = ‖v‖ := by
  have h (i) : ‖diagonalFlow t v i‖ = ‖v i‖ := by
    rw [diagonal_apply,norm_mul,phase_norm,one_mul]
  exact le_antisymm (lp.norm_mono (by norm_num) fun i => (h i).le)
    (lp.norm_mono (by norm_num) fun i => (h i).ge)

/-- The exact full-space oscillator target is a unitary operator. -/
def target (t : ℝ) : Gate where
  toFun := diagonalFlow t
  map_add' := by
    intro v w
    ext i
    change phase t i * (v i + w i) = phase t i * v i + phase t i * w i
    rw [mul_add]
  map_smul' := by
    intro a v
    ext i
    change phase t i * (a * v i) = a * (phase t i * v i)
    ring
  invFun := diagonalFlow (-t)
  left_inv := by
    intro v
    ext i
    rw [diagonal_apply,diagonal_apply,← mul_assoc,← phase_add,neg_add_cancel]
    simp [phase]
  right_inv := by
    intro v
    ext i
    rw [diagonal_apply,diagonal_apply,← mul_assoc,← phase_add,add_neg_cancel]
    simp [phase]
  norm_map' := diagonal_norm t

/-- The exact unitary multiplies each amplitude by exp(−it(j+1/2)). -/
theorem target_apply (t : ℝ) (v : State) (j : ℕ) :
    target t v j = Complex.exp ((t:ℂ)*(-Complex.I*((j:ℂ)+1/2))) * v j := rfl

/-- On every low input the true evolved vector agrees with the
finite exact orbit when the top cutoff level is unoccupied. -/
theorem target_cut {m D : ℕ} {v : State} (hv : Low m v) (hd : m+1 ≤ D) (t : ℝ) :
    orbit (oscillatorGenerators D).sum (cut D v) t = cut D (target t v) := by
  rw [orbit,oscillator_generators_sum,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  ext i
  rw [diagonal_onState,cut_apply,cut_apply,target_apply]
  by_cases hi : i.val+1 < D
  · simp [Pi.smul_apply,Complex.real_smul,← Complex.exp_eq_exp_ℂ,oscillator_energy_interior i hi]
  rw [hv _ (by omega),mul_zero,mul_zero]

/-- Zero extension takes the finite exact orbit to the true evolved
vector, with no change of phase. -/
theorem target_pad {m D : ℕ} {v : State} (hv : Low m v) (hd : m+1 ≤ D) (t : ℝ) :
    pad D (orbit (oscillatorGenerators D).sum (cut D v) t) = target t v := by
  rw [target_cut hv hd]
  exact (hv.diagonal t).pad_cut (by omega)

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
