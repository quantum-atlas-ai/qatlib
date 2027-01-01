/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TraceLoss
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A labelled family of layers and the physical matrix step in (1)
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


/-- A chronological layer family is reversed when it is
written in matrix multiplication order. -/
def written (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) := (List.ofFn layers).reverse

/-- The actual single product step of the library circuit. -/
def step (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) := productStep t (written layers)

/-- Reading the labelled chronological gates as an ordinary
matrix product reverses the list and drops only the labels. -/
theorem interpret_reverse (xs : List (Matrix (Fin D) (Fin D) ℂ × ℕ)) :
    pfInterpret xs = (xs.reverse.map Prod.fst).prod := by
  induction xs with
  | nil => simp [pfInterpret]
  | cons a xs ih =>
    have he : pfInterpret (a::xs) = pfInterpret xs * a.1 := by
      rw [show a::xs = [a] ++ xs from rfl,pfInterpret_append]
      simp [pfInterpret]
    rw [he,ih,List.reverse_cons,List.map_append,List.prod_append]
    simp

/-- At any segment count the physical ordered step agrees
factor for factor with the labelled finite-family product. -/
theorem step_power_eq (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (r : ℕ) :
    pfFamily layers t r = step layers (t/r) ^ r := by
  rw [pfFamily,pfFamilyWord,pfInterpret_repeat,interpret_reverse,step,productStep,written]
  simp only [List.map_reverse,List.map_ofFn,Function.comp_def]

/-- A Hermitian family remains Hermitian in matrix order. -/
theorem written_hermitian (hl : ∀ i, (layers i).IsHermitian) :
    ∀ A ∈ written layers, A.IsHermitian := by
  intro A ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp ha)
  exact hl i

/-- Unitarity of the physical step, including an empty list. -/
theorem step_unitary (hl : ∀ i, (layers i).IsHermitian) (t : ℝ) :
    step layers t ∈ unitaryGroup (Fin D) ℂ :=
  product_step_unitary t _ (written_hermitian hl)

/-- The Hermitian reference Hamiltonian is the actual sum
of precisely the same physical layers. -/
theorem sum_hermitian (hl : ∀ i, (layers i).IsHermitian) :
    (∑ i, layers i).IsHermitian := by
  change (∑ i, layers i)ᴴ = _
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i _ => (hl i).eq)

/-- One-step error at most αt²/2, with α given by the
pairwise commutator sum in (15). -/
theorem step_error (hl : ∀ i, (layers i).IsHermitian) (t : ℝ) :
    ‖HamiltonianEvolution (∑ i, layers i) t - step layers t‖ ≤ pfCommutatorSum layers/2*t^2 := by
  have hh := product_formula_finite_family_segmented D m 1 layers t (by decide) hl
  rw [step_power_eq,Nat.cast_one,div_one,pow_one,norm_sub_rev] at hh
  exact hh.trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
