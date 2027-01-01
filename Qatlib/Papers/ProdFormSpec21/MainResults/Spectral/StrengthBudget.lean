/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LabelledLayers
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.StrengthCrossing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A weighted commutator budget for arbitrary local layer groupings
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


/-- A square-summed local norm controls the entire grouped commutator
budget. In particular a term may touch arbitrarily many sites and a
site may participate in arbitrarily many sufficiently weak terms. -/
theorem strength_budget (h : Supported op sites gs.flatten) :
    mass (labelledLayers op gs) ≤ (∑ j, strength op sites j gs.flatten) ∧
    budget (labelledLayers op gs) ≤ ∑ j, (strength op sites j gs.flatten)^2 := by
  induction gs with
  | nil => simp [labelledLayers,grouped,mass,budget,strength]
  | cons us gs ih =>
    rw [List.flatten_cons] at h
    have hu : ∀ a ∈ us, a ∈ us++gs.flatten :=
      fun a ha => List.mem_append.mpr (.inl ha)
    have hv : ∀ a ∈ gs.flatten, a ∈ us++gs.flatten :=
      fun a ha => List.mem_append.mpr (.inr ha)
    obtain ⟨ha,hb⟩ := ih (h.restrict hv)
    rw [labelled_cons,mass,budget,labelled_sum,List.flatten_cons]
    constructor
    · simp only [strength_append,Finset.sum_add_distrib]
      exact add_le_add (charge_sum (h.restrict hu)) ha
    have hc := charge_crossing (us := us) (vs := gs.flatten) (op := op) (sites := sites)
      (fun a ha b hb => h.2 a (hu a ha) b (hv b hb))
    exact (add_le_add hc hb).trans (strength_square _ _ _ _)

/-- Uniform per-site strength implies the corresponding mean-square
bound, including the case of an empty collection of sites. -/
theorem strength_uniform (h : ∀ j, strength op sites j us ≤ J₀) :
    ∑ j, (strength op sites j us)^2 ≤ J₀^2*N := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => pow_le_pow_left₀ (strength_nonneg op sites j us) (h j) 2)).trans_eq ?_
  simp [mul_comm]

/-- A bound on root mean square strength alone controls the sum
of strengths. This permits inhomogeneity among the sites. -/
theorem strength_total (hj : 0 ≤ J₀)
    (h : ∑ j, (strength op sites j us)^2 ≤ J₀^2*N) :
    ∑ j, strength op sites j us ≤ J₀*N := by
  have hh := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j => strength op sites j us)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ N)).trans_eq (by ring))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
