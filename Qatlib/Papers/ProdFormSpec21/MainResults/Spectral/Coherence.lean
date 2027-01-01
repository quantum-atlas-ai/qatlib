/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SourceMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact interference amplitude including unmatched components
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


/-- The interference amplitude of two Hamiltonian
evolutions for the same initial state and total time. -/
def coherence (F G : Matrix (Fin D) (Fin D) ℂ) (v : EuclideanSpace ℂ (Fin D)) (t : ℝ) :=
  ⟪act (HamiltonianEvolution F t) v,act (HamiltonianEvolution G t) v⟫_ℂ

/-- Complex conjugation changes the sign of a real phase. -/
theorem phase_star (t : ℝ) : star (phase t) = phase (-t) := by
  rw [phase,RCLike.star_def,← Complex.exp_conj,phase]
  simp

/-- A basis coefficient times its reversed overlap equals
the real weight of that basis component. -/
theorem overlap_weight (v w : EuclideanSpace ℂ (Fin D)) :
    ⟪v,w⟫_ℂ * ⟪w,v⟫_ℂ = ((‖⟪v,w⟫_ℂ‖^2 : ℝ):ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    inner_conj_symm,mul_comm]

/-- Exact interference formula of Appendix C, including
all components away from the matched energy. -/
theorem coherence_sum (he : act F v = (E:ℂ) • v) (hg : Energies G e u) (t : ℝ) :
    coherence F G v t =
      ∑ j, phase (t*(E-u j))*((‖⟪e j,v⟫_ℂ‖^2:ℝ):ℂ) := by
  have ha : act (HamiltonianEvolution G t) v =
      ∑ j, ⟪e j,v⟫_ℂ • (phase (-t*u j) • e j) := by
    calc
      _ = act (HamiltonianEvolution G t) (∑ j, ⟪e j,v⟫_ℂ • e j) := by rw [e.sum_repr']
      _ = _ := by simp only [map_sum,map_smul,eigenphase (hg _)]
  rw [coherence,ha,eigenphase he,inner_smul_left,starRingEnd_apply,phase_star,
    inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [inner_smul_right,inner_smul_right,← overlap_weight,
    show t*(E-u j) = -(-t*E)+ -t*u j by ring,phase_add]
  ring

/-- The exact interference formula applies to any generator
of the actual one-step unitary and all segment counts. -/
theorem step_coherence (hf : Effective U G δ) (F : Matrix (Fin D) (Fin D) ℂ)
    (v : EuclideanSpace ℂ (Fin D)) (L : ℕ) :
    ⟪act (HamiltonianEvolution F (L*δ)) v,act (U^L) v⟫_ℂ =
      coherence F G v (L*δ) := by
  rw [← hf.2.1,pf_evolution_pow,coherence]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
