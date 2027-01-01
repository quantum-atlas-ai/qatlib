/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ParallelGroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resource bounds for the assignment of local terms to parallel rounds
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}


/-- The number of nonempty terms, the assigned width and the number
of scheduled rounds have separate bounds. The depth estimate uses
the number of groups, while every individual gate is still charged
in the size estimate. -/
theorem assignment_counts (hn : 0 < N)
    (hs : ∀ a ∈ us, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j us ≤ c₀) :
    ∃ gs, DisjointGroups sites (slotCount N) gs ∧ gs.flatten.Perm us ∧
      gs.flatten.length ≤ c₀*N ∧
      (gs.length:ℝ) ≤ (k+2:ℝ)*c₀*Real.sqrt N := by
  obtain ⟨gs,hg,hl,hp⟩ := parallel_partition hn hs hd
  refine ⟨gs,hg,hp,?_,?_⟩
  · rw [hp.length_eq]
    exact incidence_length (fun a ha => (hs a ha).1) hd
  rw [hl,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  have hw : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt];exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left (slot_range hn).2 (Nat.cast_nonneg c₀ : (0:ℝ) ≤ c₀),
    mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ k*(c₀:ℝ))]

/-- The maximum permitted incidence gives a sufficient
per-site norm condition by direct summation. -/
theorem incident_unit (hj : 0 ≤ J₀) (h : ∀ a ∈ us, ‖op a‖ ≤ J₀)
    (hd : ∀ j, incidence sites j us ≤ c₀) (hh : J₀*c₀ ≤ 1) (j : Fin N) :
    strength op sites j us ≤ 1 :=
  (incidence_strength h j).trans ((mul_le_mul_of_nonneg_left
    (by exact_mod_cast hd j : (incidence sites j us:ℝ) ≤ c₀) hj).trans hh)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
