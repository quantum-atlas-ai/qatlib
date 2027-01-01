/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.GeneralMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit general-case step schedule, without diagonal cancellation

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace GeneralQPE

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
variable {K C R : ℝ}


/-- Unrounded segment scale before the cost of the controlled powers. -/
def scale (N : ℕ) (K t ε : ℝ) := K*N*t^2/ε

/-- Rounding up guarantees both the required short step and the scaled energy tolerance. -/
theorem select (hn : 0 < N) (hk : 0 < K) (hε : 0 < ε) (he : ε ≤ t) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < 10*scale N K t ε + 1 ∧
      0 < t/L ∧ (L:ℝ)*(t/L)=t ∧
      (t/L)*(K*N) ≤ 1/10 ∧ t*((t/L)*(K*N)) ≤ ε/10 := by
  have ht := hε.trans_le he
  let q := 10*scale N K t ε
  have hp : 0 < q := by unfold q scale; positivity
  let L := ⌈q⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr hp
  have hu : 10*(K*N*t^2/ε) ≤ L := Nat.le_ceil q
  have hh : t*((t/L)*(K*N)) ≤ ε/10 := by
    field_simp at hu ⊢
    linarith only [hu]
  refine ⟨L,hL,Nat.ceil_lt_add_one hp.le,by positivity,by field_simp,?_,hh⟩
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh,he]

/-- For a count selected from this scale every input level has a nearby effective
energy, and the full effective generator obeys the phase tolerance. -/
theorem acceptable (hl : HermitianLayers xs) (hs : LinearSize xs N K)
    (he : Energies xs.sum e u) (hL : 0 < L)
    (ht : 0 < t) (hz : (t/L)*(K*N) ≤ 1/10) (hb : t*((t/L)*(K*N)) ≤ ε/10) :
    ∃ (F : Matrix (Fin D) (Fin D) ℂ) (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
        (r : Fin D → ℝ), Effective (productStep (t/L) xs) F (t/L) ∧
      productStep (t/L) xs ^ L = HamiltonianEvolution F t ∧ Energies F f r ∧
      t*‖xs.sum-F‖ ≤ ε/10 ∧ ∀ i, ∃ j, t*|r j-u i| ≤ ε/10 := by
  have hδ : 0 < t/L := by positivity
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary _ _ hl) hδ
  have hm := (mul_le_mul_of_nonneg_left hs.1 hδ.le).trans hz
  have hu := (generator_difference hl hδ hm hf).trans (mul_le_mul_of_nonneg_left hs.2 hδ.le)
  rw [norm_sub_rev] at hu
  have hh := (mul_le_mul_of_nonneg_left hu ht.le).trans hb
  have hr := hermitian_basis hf.1
  refine ⟨F,_,_,hf,?_,hr,hh,fun i => ?_⟩
  · rw [← hf.2.1,pf_evolution_pow,mul_div_cancel₀ _ (by positivity : (L:ℝ) ≠ 0)]
  obtain ⟨j,hj⟩ := he.nearby hr i
  exact ⟨j,(mul_le_mul_of_nonneg_left hj ht.le).trans hh⟩

end GeneralQPE

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
