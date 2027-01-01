/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RealLine
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Chain
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation for two layers, nearest-neighbor chains and real Hermitian layers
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


/-- The commutator of any matrix with the total Hermitian
Hamiltonian has zero expectation on a true eigenstate. -/
theorem total_cancellation (hf : F.IsHermitian) (he : act F v = (E:ℂ) • v)
    (G : Matrix (Fin D) (Fin D) ℂ) : ⟪v,act (pfComm G F) v⟫_ℂ = 0 := by
  rw [pfComm,act_sub,act_mul,act_mul,inner_sub_right,hermitian_pair hf,he,
    map_smul,inner_smul_right,inner_smul_left]
  simp

/-- An ordered nearest-neighbor interaction chain satisfies
the cancellation hypothesis for every eigenvector. -/
theorem chain_cancels (hl : HermitianLayers xs) (hc : Chain xs)
    (he : act xs.sum v = (E:ℂ) • v) : Cancels xs v := by
  rw [Cancels,leading_chain hc]
  exact total_cancellation hl.total he _

/-- Any two Hermitian layers suffice, without commutation
between the two layers or a choice of real basis. -/
theorem two_cancels (hf : F.IsHermitian) (hg : G.IsHermitian)
    (he : act (F+G) v = (E:ℂ) • v) : Cancels [F,G] v := by
  have h : HermitianLayers [F,G] := by
    intro A ha
    simp at ha
    rcases ha with rfl|rfl
    · exact hf
    exact hg
  exact chain_cancels h (by simp [Chain]) (E := E) (by simpa using he)

/-- A real eigenline may be presented with an arbitrary complex
phase. Its expectation of a commutator of symmetric matrices
still vanishes. -/
theorem real_commutator (hf : F.IsSymm) (hg : G.IsSymm)
    (hv : star v.ofLp = a • v.ofLp) : expectOf (pfComm F G) v.ofLp = 0 := by
  have h (A : Matrix (Fin D) (Fin D) ℂ) :
      expectOf A v.ofLp = a * ∑ i, v i * (A *ᵥ v.ofLp) i := by
    rw [expectOf,Qatlib.Foundations.PureStateMath.Inner,hv,smul_dotProduct]
    rfl
  rw [pfComm,expectOf_sub,h,h,sub_eq_zero]
  simp only [← mulVec_mulVec]
  rw [sum_mulVec_symm F _ _ hf,sum_mulVec_symm G _ _ hg]
  exact congrArg (a * ·) (Finset.sum_congr rfl (fun i _ => mul_comm _ _))

/-- The sum of symmetric layers is symmetric. -/
theorem symmetric_sum (h : ∀ A ∈ xs, A.IsSymm) : xs.sum.IsSymm := by
  induction xs with
  | nil => exact isSymm_zero
  | cons F xs ih =>
    exact (h _ List.mem_cons_self).add
      (ih (fun A ha => h A (List.mem_cons_of_mem _ ha)))

/-- All signed pair terms vanish in expectation for this
eigenline, and therefore so does their full ordered sum. -/
theorem real_leading (h : ∀ A ∈ xs, A.IsSymm) (hv : star v.ofLp = a • v.ofLp) :
    expectOf (leading xs) v.ofLp = 0 := by
  induction xs with
  | nil => exact expectOf_zero _
  | cons F xs ih =>
    have hh := fun A (ha : A ∈ xs) => h A (List.mem_cons_of_mem _ ha)
    rw [leading,expectOf_add,real_commutator (h _ List.mem_cons_self) (symmetric_sum hh) hv,
      ih hh,add_zero]

/-- For real Hermitian layers the isolated eigenstate in the
paper automatically obeys the cancellation, independently
of the phase used by the supplied spectral basis. -/
theorem real_cancels (hl : HermitianLayers xs) (h : ∀ A ∈ xs, A.IsSymm)
    (he : Energies xs.sum e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap) :
    Cancels xs (e i) := by
  obtain ⟨a,ha⟩ := conjugate_line hl.total (symmetric_sum h) he hg hs
  have hh := real_leading h ha
  rw [expectOf,← BornBridge.inner_euclidean_fromVec,← act_gate] at hh
  exact hh

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
