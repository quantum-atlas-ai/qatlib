/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.GeneralBorn
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.GeneralCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ordinary QPE comparison without assuming cancellation or an isolated eigenstate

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


/-- Page seven in the counted gate model. A linear layer count and the indicated
generator budgets give a serial gate bound and an event of constant Born probability.
No matching of a single effective eigenvector is postulated. -/
theorem ordinary (hn : 0 < N) (hk : 0 < K) (hε : 0 < ε) (het : ε ≤ t)
    (hm : 2 < m) (hw : (m:ℝ)*ε ≤ C)
    (hl : HermitianLayers xs) (hs : LinearSize xs N K) (hc : (xs.length:ℝ) ≤ R*N)
    (he : Energies xs.sum e u) (ht : 1 ≤ |u i| * t) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < 10*scale N K t ε+1 ∧
      let Q := fullWord m (t/L) xs L
      IsUnitaryCircuit Q ∧ QueryCount Q = 0 ∧
      (GateCount Q:ℝ) ≤ (2+11*R)*C*K*(N:ℝ)^2*t^2/ε^2 ∧
      99/100*(4/Real.pi^2) ≤ MarginalProbLeft
        (Run 1 Q (TensorState (Ket (⟨0,by omega⟩ : Fin m))
          (TensorState (Ket false) (e i).ofLp))) (window m (u i) t ε) ∧
      ∃ (F : Matrix (Fin D) (Fin D) ℂ) (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
        (r : Fin D → ℝ), Effective (productStep (t/L) xs) F (t/L) ∧
        Energies F f r ∧ ∃ j, t*|r j-u i| ≤ ε/10 := by
  have hp : 0 < m := by omega
  have ht' := hε.trans_le het
  obtain ⟨L,hL,hb,_,_,hz,ha⟩ := select hn hk hε het
  obtain ⟨F,f,r,hf,hq,hg,hu,hv⟩ := acceptable hl hs he hL ht' hz ha
  obtain ⟨hc₁,hc₂,hc₃,_⟩ := full_word_spec hp hl (t/L) L (e i).ofLp
  refine ⟨L,hL,hb,hc₁,hc₂,?_,?_,F,f,r,hf,hg,hv i⟩
  · rw [hc₃]
    exact count hn hε hb hp hw hc (rounded (phase_size hs he ht' ht) hε het)
  rw [compiled hl hp,hq]
  exact success he hg hm ht' hε hu i

end GeneralQPE

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
