/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The explicit state and error readouts of the repeated circuit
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
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit

/-- Exact reference output after L steps of length t. -/
def reference (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (L : ℕ)
    (v : EuclideanSpace ℂ (Fin D)) :=
  ApplyGate (HamiltonianEvolution (∑ i, layers i) (L*t)) v.ofLp

/-- Output of the actual repeated layer circuit on the same
input, in the function-valued state representation. -/
def digital (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (L : ℕ)
    (v : EuclideanSpace ℂ (Fin D)) :=
  Run 1 (execution layers t L) v.ofLp

/-- The reference output in the Euclidean space is precisely
the action of the true Hamiltonian evolution. -/
theorem reference_eq (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (L : ℕ)
    (v : EuclideanSpace ℂ (Fin D)) :
    toEuclidean_fromVec (reference layers t L v) =
      act (HamiltonianEvolution (∑ i, layers i) (L*t)) v := by
  rw [reference,← act_gate]
  rfl

/-- Execution of the physical circuit agrees with the power
of the ordered product on this same Euclidean vector. -/
theorem digital_eq (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (L : ℕ)
    (v : EuclideanSpace ℂ (Fin D)) :
    toEuclidean_fromVec (digital layers t L v) = act (step layers t ^ L) v := by
  rw [digital,execution,run_product_formula,← act_gate]
  rfl

/-- The actual fidelity and phase readouts of Corollary 1
for an input eigenstate and any repetition count. -/
theorem physical_defects (hl : ∀ i, (layers i).IsHermitian)
    (he : Energies (∑ i, layers i) e u) (ht : 0 < t) (hb : t*‖∑ i, layers i‖ ≤ 1)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) (L : ℕ) :
    let v := reference layers t L (e i)
    let w := digital layers t L (e i)
    Normalized v ∧ Normalized w ∧
    |phaseDefect v w| ≤ 4 * (L * scale layers t * t^2) ∧
    0 ≤ fidelityDefect v w ∧
    fidelityDefect v w ≤ min ((4 * scale layers t * t / gap)^2)
      ((L * scale layers t * t^2)^2) := by
  dsimp only [phaseDefect,fidelityDefect]
  rw [normalized_iff_norm_toEuclidean_fromVec,normalized_iff_norm_toEuclidean_fromVec,
    ← inner_euclidean_fromVec,reference_eq,digital_eq]
  exact corollary_one hl he ht hb hg hs L

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
