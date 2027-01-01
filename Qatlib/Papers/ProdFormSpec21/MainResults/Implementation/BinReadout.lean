/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinProbability
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinOffset
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinTolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the matched success constant at the true closest label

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


namespace TrueBin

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
open Filter
variable {c d β φ : ℝ} {h₀ : ℕ}


/-- For large enough grids the closest label of the true phase can lose the
nearest-bin constant even after allowing for all unmatched contributions.
The input remains the exact true eigenstate. -/
theorem displaced (hk : 100*cost ≤ K) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m, (z.val:ℝ)/m=1/2 →
      ∀ L : ℕ, (L:ℝ)^2 = K^2*m →
      let t := time m (margin K)
      let δ := t/L
      ∃ (F : Matrix (Fin 2) (Fin 2) ℂ)
          (f : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
          (r : Fin 2 → ℝ) (j : Fin 2),
        Effective (productStep δ (echoList 8)) F δ ∧ Energies F f r ∧
        t*|r j-1| < 1/(m:ℝ) ∧ 1-‖⟪f j,computational 0⟫_ℂ‖^2 ≤ 1/(m:ℝ) ∧
        MarginalProbLeft (qpeOutput m (productStep δ (echoList 8)^L)
          (computational 0).ofLp) {z} < ‖⟪f j,computational 0⟫_ℂ‖^2*(4/Real.pi^2) := by
  obtain ⟨hp,hb⟩ := margin_range hk
  obtain ⟨n,hn⟩ := exists_nat_gt (8/margin K)
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop n,strict_mass hp] with m hm h hn'
  intro z hz L hL t δ
  have hs : 8 ≤ (m:ℝ)*margin K :=
    ((div_lt_iff₀ hp).mp (hn.trans_le (Nat.cast_le.mpr h))).le
  obtain ⟨ht,hu⟩ := time_bounds hm hp hb
  obtain ⟨hℓ,_,hd,hc,_⟩ := step_ok hk hm ht hu hL
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary δ _ (echo_layers 8).1) hd
  have hr := hermitian_basis hf.1
  obtain ⟨j,h₁,h₂,h₃⟩ := echo_data hd hc hf hr
  obtain ⟨hl,hh,he⟩ := error_budget hk hm ht hu hL h₁ h₂
  have hw := h₃.trans (small_defect hk hm ht hu hL)
  have hz' := loss hm hp hb hs z hz hl hh.le
  have hm' : 0 < m := by omega
  refine ⟨F,_,_,j,hf,hr,he,hw,?_⟩
  have hi : (L:ℝ)*δ=t := mul_div_cancel₀ _ (by positivity)
  have hx : productStep δ (echoList 8)^L = HamiltonianEvolution F t := by
    rw [← hf.2.1,pf_evolution_pow,hi]
  rw [hx]
  exact (mixture hr (computational.orthonormal.1 0) hm' z t j hz').trans_lt
    (hn' _ (sq_nonneg _) hw)

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
