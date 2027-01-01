/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TheoremOne
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Decompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The phase and both fidelity branches of Corollary 1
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


/-- One-dimensional spectral complement on an arbitrary
state is the actual orthogonal remainder. -/
theorem singleton_remainder (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (i : Fin D) (v : EuclideanSpace ℂ (Fin D)) :
    remainder (e i) v = act (region e {i}ᶜ) v := by
  rw [region_complement,act_sub,act_one,region_action,Finset.sum_singleton]
  rfl

/-- The exact and repeated product outputs on an arbitrary
state obey the ordinary time-accumulating bound. -/
theorem vector_error (hl : ∀ i, (layers i).IsHermitian) (ht : 0 ≤ t)
    (hv : ‖v‖ = 1) (L : ℕ) :
    ‖act (step layers t ^ L) v -
      act (HamiltonianEvolution (∑ i, layers i) (L*t)) v‖ ≤ L * scale layers t * t^2 := by
  rw [norm_sub_rev,← act_sub]
  refine (act_le _ _).trans ?_
  rw [hv,mul_one]
  exact total_error hl ht L

/-- The uniform-in-time branch of (17) at a single isolated
eigenvalue. The gap refers to the original Hamiltonian. -/
theorem isolated_remainder (hl : ∀ i, (layers i).IsHermitian)
    (he : Energies (∑ i, layers i) e u) (ht : 0 < t) (hb : t*‖∑ i, layers i‖ ≤ 1)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) (L : ℕ) :
    let v := act (HamiltonianEvolution (∑ i, layers i) (L*t)) (e i)
    let w := act (step layers t ^ L) (e i)
    ‖remainder v w‖ ≤ 4 * scale layers t * t / gap := by
  have hh := he.phase_separated ht hb hs
  have hp : 0 < t*gap/2 := by positivity
  have hm := (he.evolution t).evolved (J := ({i} : Finset (Fin D))ᶜ) hp
    (fun j hj => hh i (Finset.mem_singleton_self _) j (Finset.mem_compl.mp hj))
    (step_unitary hl t) (e.orthonormal.1 i) (he.evolution t i) L
  dsimp only
  rw [eigenphase (he i),remainder_phase (phase_norm _),singleton_remainder]
  exact hm.trans (phase_ratio hl ht hg)

/-- A normalized exact trajectory and a normalized physical
word output with both branches of the fidelity bound.
The angle is the actual principal argument. -/
theorem corollary_one (hl : ∀ i, (layers i).IsHermitian)
    (he : Energies (∑ i, layers i) e u) (ht : 0 < t) (hb : t*‖∑ i, layers i‖ ≤ 1)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) (L : ℕ) :
    let v := act (HamiltonianEvolution (∑ i, layers i) (L*t)) (e i)
    let w := act (step layers t ^ L) (e i)
    let θ := Complex.arg ⟪v,w⟫_ℂ
    let loss := 1 - ‖⟪v,w⟫_ℂ‖^2
    ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
    |θ| ≤ 4 * (L * scale layers t * t^2) ∧ 0 ≤ loss ∧
    loss ≤ min ((4 * scale layers t * t / gap)^2) ((L * scale layers t * t^2)^2) := by
  have hv := (act_unitary (hamiltonianEvolution_unitary (sum_hermitian hl) (L*t))
    (e i)).trans (e.orthonormal.1 i)
  have hw := (act_unitary (step_power (step_unitary hl t) L).1 (e i)).trans (e.orthonormal.1 i)
  have h₁ := vector_error hl ht.le (e.orthonormal.1 i) L
  have h₂ := isolated_remainder hl he ht hb hg hs L
  refine ⟨hv,hw,(phase_le hv _).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)),?_,?_⟩
  · rw [fidelity_identity hv hw]
    exact sq_nonneg _
  rw [fidelity_identity hv hw]
  exact le_min (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((remainder_le hv _).trans h₁) 2)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
