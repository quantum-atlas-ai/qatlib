/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Effective
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Cubic
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Linearize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local inverse control and uniqueness of the effective generator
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
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}


/-- The whole actual product is within time times the total
layer mass of the identity. -/
theorem product_distance (h : HermitianLayers xs) (ht : 0 ≤ t) :
    ‖productStep t xs - 1‖ ≤ t * mass xs := by
  induction xs with
  | nil => simp [productStep,mass]
  | cons F xs ih =>
    have he : productStep t (F::xs) - 1 =
        HamiltonianEvolution F t * (productStep t xs - 1) +
          (HamiltonianEvolution F t - 1) := by
      rw [mul_sub,mul_one,productStep,productStep,List.map_cons,List.prod_cons]
      abel
    rw [he,mass]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (hamiltonianEvolution_unitary h.head t)]
    exact (add_le_add (ih h.tail) (identity_distance h.head ht)).trans_eq (by ring)

/-- Inverting the local linearization of a finite exponential.
This bound becomes informative before the short-time map can
wrap the generator spectrum. -/
theorem inverse_estimate (hf : F.IsHermitian) (hg : G.IsHermitian) (ht : 0 ≤ t) :
    t*(1-t*(‖F‖+‖G‖))*‖F-G‖ ≤
      ‖HamiltonianEvolution F t - HamiltonianEvolution G t‖ := by
  have hh := norm_sub_norm_le (t • rotate (F-G))
    (HamiltonianEvolution F t - HamiltonianEvolution G t)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,rotate_norm,
    norm_sub_rev (t • rotate (F-G))] at hh
  have hi := hh.trans (linear_bound hf hg ht)
  linarith only [hi]

/-- The principal effective generator of the physical product
has norm at most four times the total layer mass. -/
theorem Effective.mass_bound (h : Effective (productStep t xs) F t)
    (hl : HermitianLayers xs) (ht : 0 < t) : ‖F‖ ≤ 4*mass xs := by
  refine (h.norm_le ht).trans ?_
  rw [div_le_iff₀ ht]
  linarith only [product_distance hl ht.le]

/-- The short-step principal generator is unique as a matrix,
independently of which spectral basis was used to construct it. -/
theorem effective_unique (hl : HermitianLayers xs) (ht : 0 < t)
    (hm : t*mass xs ≤ 1/10)
    (hf : Effective (productStep t xs) F t) (hg : Effective (productStep t xs) G t) :
    F = G := by
  have hh := inverse_estimate hf.1 hg.1 ht.le
  rw [hf.2.1,hg.2.1,sub_self,norm_zero] at hh
  have ha := mul_le_mul_of_nonneg_left (hf.mass_bound hl ht) ht.le
  have hb := mul_le_mul_of_nonneg_left (hg.mass_bound hl ht) ht.le
  have hi : 0 < 1-t*(‖F‖+‖G‖) := by linarith only [ha,hb,hm]
  by_contra hn
  exact hh.not_gt (mul_pos (mul_pos ht hi) (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
