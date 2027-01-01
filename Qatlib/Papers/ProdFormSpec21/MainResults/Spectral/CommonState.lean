/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EnergyPhases
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact arbitrary-step evolution on frustration-free common states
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


/-- Every individual term admits the same eigenstate, with
its own real energy. This includes the frustration-free
ground-state condition used in the paper. -/
def Common (xs : List (Matrix (Fin D) (Fin D) ℂ)) (v : EuclideanSpace ℂ (Fin D)) :=
  ∀ A ∈ xs, ∃ x : ℝ, act A v = (x:ℂ) • v

/-- Common eigenvectors remain common after removing a layer. -/
theorem Common.tail (h : Common (F::xs) v) : Common xs v :=
  fun A ha => h A (List.mem_cons_of_mem _ ha)

/-- A common eigenstate evolves with its exact summed
energy for every real time, with no small-step hypothesis. -/
theorem Common.evolution (h : Common xs v) :
    ∃ x : ℝ, act xs.sum v = (x:ℂ) • v ∧
      ∀ t, act (productStep t xs) v = phase (-t*x) • v := by
  induction xs with
  | nil =>
    refine ⟨0,by simp,fun t => ?_⟩
    simp [productStep,phase]
  | cons A xs ih =>
    obtain ⟨x,hx⟩ := h A List.mem_cons_self
    obtain ⟨y,hy,hp⟩ := ih h.tail
    refine ⟨x+y,?_,fun t => ?_⟩
    · rw [List.sum_cons,map_add,_root_.add_apply,hx,hy,Complex.ofReal_add,add_smul]
    have he : productStep t (A::xs) = HamiltonianEvolution A t * productStep t xs := rfl
    rw [he,act_mul,hp,map_smul,eigenphase hx,mul_add,phase_add,← mul_smul,mul_comm (phase _)]

/-- Exactness at every segment count on the given common
state, with all phases retained. -/
theorem Common.exact (h : Common xs v) (t : ℝ) (L : ℕ) :
    act (productStep t xs ^ L) v = act (HamiltonianEvolution xs.sum (L*t)) v := by
  obtain ⟨x,hx,hp⟩ := h.evolution
  rw [eigenphase hx]
  induction L with
  | zero => simp [phase]
  | succ L ih =>
    rw [pow_succ',act_mul,ih,map_smul,hp,← mul_smul,← phase_add,
      show -(L*t)*x + -t*x = -(((L+1:ℕ):ℝ)*t)*x by push_cast;ring]

/-- If the elementary terms have a common eigenstate,
so do their grouped layers, even with repeated terms. -/
theorem Common.group {gs : List (List (Matrix (Fin D) (Fin D) ℂ))}
    (h : Common gs.flatten v) : Common (gs.map List.sum) v := by
  intro F hF
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hF
  have hh : Common ys v := fun A hA => h A (List.mem_flatten.mpr ⟨_,hy,hA⟩)
  obtain ⟨x,hx,_⟩ := hh.evolution
  exact ⟨x,hx⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
