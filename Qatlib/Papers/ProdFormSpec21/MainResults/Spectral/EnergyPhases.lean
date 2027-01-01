/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.UnitaryBasis
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Cluster
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Angles
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Scale
public import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Converting energy gaps to phase gaps for the physical Trotter step
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace


/-- Exact phase labels at a given physical step. -/
def phases (u : Fin D → ℝ) (t : ℝ) := fun i => phase (-t*u i)

/-- A gap between the selected energies and all the others.
No lower bound is imposed between two selected energies. -/
def EnergyGap (u : Fin D → ℝ) (J : Finset (Fin D)) (gap : ℝ) :=
  ∀ j ∈ J, ∀ i ∉ J, gap ≤ |u i-u j|

/-- Exact evolution multiplies an eigenvector by its signed
phase, in the Euclidean state representation. -/
theorem eigenphase (he : act F v = (E:ℂ) • v) (t : ℝ) :
    act (HamiltonianEvolution F t) v = phase (-t*E) • v := by
  have hx : F *ᵥ v.ofLp = (E:ℂ) • v.ofLp := congrArg WithLp.ofLp he
  have ha := Qatlib.Papers.AnalogDigital96.MainResults.hamiltonianEvolution_eigenvector
    F v.ofLp E t hx
  rw [phase,show Complex.I*((-t*E:ℝ):ℂ) = -Complex.I*(t:ℂ)*E by push_cast;ring]
  exact WithLp.ofLp_injective 2 ha

/-- The same energy basis diagonalizes the exact step. -/
theorem Energies.evolution (he : Energies F e u) (t : ℝ) :
    Diagonalizes (HamiltonianEvolution F t) e (phases u t) :=
  fun i => eigenphase (he i) t

/-- A short enough step avoids all phase wraps for energy
differences of the true Hamiltonian. -/
theorem Energies.no_wrap (he : Energies F e u) (ht : 0 < t)
    (hb : t*‖F‖ ≤ 1) (i j : Fin D) : t*|u i-u j| ≤ Real.pi := by
  have hi := he.bounded i
  have hj := he.bounded j
  have hh : |u i-u j| ≤ ‖F‖+‖F‖ := (by simpa using abs_sub_le (u i) 0 (u j) : |u i-u j| ≤ |u i| + |u j|).trans (add_le_add hi hj)
  exact (mul_le_mul_of_nonneg_left hh ht.le).trans (by linarith only [hb,Real.pi_gt_three])

/-- The gap in real energy gives the required two-sided
separation in the unitary spectrum with explicit constants. -/
theorem Energies.phase_separated (he : Energies F e u) (ht : 0 < t)
    (hb : t*‖F‖ ≤ 1) (hs : EnergyGap u J gap) :
    Separated (phases u t) J (t*gap/2) :=
  fun j hj i hi => phase_gap ht (hs j hj i hi) (he.no_wrap ht hb i j)

/-- One-step error divided by the step phase gap is
controlled solely by the indicated physical energy scale. -/
theorem phase_ratio (hl : ∀ i, (layers i).IsHermitian)
    (ht : 0 < t) (hg : 0 < gap) :
    2*‖HamiltonianEvolution (∑ i, layers i) t - step layers t‖/(t*gap/2) ≤
      4*scale layers t*t/gap := by
  rw [div_le_div_iff₀ (by positivity) hg]
  linarith only [mul_le_mul_of_nonneg_right (one_step hl ht.le) hg.le]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
