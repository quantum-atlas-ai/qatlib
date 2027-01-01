/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalPhase
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.CommonState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact off-grid measurement for frustration-free common states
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
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
variable {σ : Fin D ≃ (Fin N → Bool)}
variable {d₁ d₂ g₁ g₂ : ℕ}
variable {R₁ R₂ : List (Circuit (ParallelData W₀ m D))}
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
variable {K₀ C₀ R₀' : ℝ} {ws : List (List τ)}


/-- A common eigenstate of every term is an exact eigenstate
of every product step in every ordering. The phase is the phase
of the energy of the sum, for any duration. -/
theorem common_single_step {xs : List (Matrix (Fin D) (Fin D) ℂ)}
    (hc : Common xs v) (he : act xs.sum v = (E:ℂ) • v) (t : ℝ) :
    ApplyGate (productStep t xs) v.ofLp =
      Complex.exp (2*Real.pi*Complex.I*turns (-t*E)) • v.ofLp := by
  have hh := hc.exact t 1
  rw [pow_one,Nat.cast_one,one_mul,eigenphase he] at hh
  rw [turns_phase]
  exact congrArg WithLp.ofLp hh

/-- The nearest bin for a common eigenstate has the original
off-grid QPE probability with no overlap loss. -/
theorem common_nearest {xs : List (Matrix (Fin D) (Fin D) ℂ)}
    (hc : Common xs v) (he : act xs.sum v = (E:ℂ) • v)
    (hv : ‖v‖ = 1) (t : ℝ) (hm : 2 < m) :
    ∃ a : Fin m, bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*E)) ≤ 1/(2*(m:ℝ)) ∧
      4/Real.pi^2 ≤ MarginalProbLeft (qpeOutput m (productStep t xs) v.ofLp) {a} := by
  have hm' : 0 < m := by omega
  obtain ⟨a,ha,hp⟩ := phase_estimation_best_approx_success m (turns (-t*E)) hm
    (Int.fract_nonneg _) (Int.fract_lt_one _)
  have hq := (offgrid_qpe_eigen_and_spectral_law m (productStep t xs) v.ofLp _
    hm').1 (common_single_step hc he t)
  have hn : Normalized v.ofLp := (normalized_iff_norm_toEuclidean_fromVec _).mpr hv
  refine ⟨a,ha,?_⟩
  rw [hq,marginalProbLeft_tensorState _ hn]
  rw [← actual_kernel_bhmt m hm'] at hp
  simpa only [MeasureProb,Finset.sum_singleton,BornProb] using hp

/-- The phase measurement under a single parallel pass realizes
the common-state guarantee on the actual enlarged register. -/
theorem common_readout (t : ℝ) (hm : 2 < m) (hv : ‖v‖ = 1)
    (h : Supported op sites gs.flatten) (hd : DisjointGroups sites W₀ gs)
    (hc : Common (gs.flatten.map op) v) (he : act (gs.flatten.map op).sum v = (E:ℂ) • v) :
    ∃ a : Fin m, bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*E)) ≤ 1/(2*(m:ℝ)) ∧
      4/Real.pi^2 ≤ phaseProbability
        (Run 1 (phaseRows W₀ m op t gs 1).flatten
          (phaseInput W₀ (by omega : 0 < m) v.ofLp)) a := by
  obtain ⟨a,ha,hp⟩ := common_nearest hc he hv t hm
  refine ⟨a,ha,?_⟩
  rw [parallel_output (by omega : 0 < m) t 1 h hd,phase_empty,
    flag_marginal,pow_one,grouped_exponential h hd]
  exact hp

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
