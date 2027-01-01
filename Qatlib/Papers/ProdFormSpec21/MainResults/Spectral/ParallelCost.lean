/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.HostAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A square-root cost per product segment including the work-bit overhead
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


/-- Charging a full work-bit fill and erasure in every segment
is an upper bound on the actual cost, which pays these only once. -/
theorem parallel_overhead (hL : 0 < L) (m w r : ℕ) :
    parallelCost m w L r ≤ phaseCost m L (r+2*w) := by
  have hh : 2*w ≤ L*(2*w) := by
    have hw := Nat.mul_le_mul_right (2*w) (show 1 ≤ L from hL)
    rwa [one_mul] at hw
  rw [parallelCost,phaseCost,mul_add L]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : 2*w + L*r ≤ L*r + L*(2*w))) _

/-- Constant in the parallel depth comparison, with the work-bit
copy and cleanup pulses counted explicitly. -/
def widthFactor (k d : ℕ) := ((k:ℝ)+2)*d+4

/-- The round count with a full copy overhead fits the claimed
square-root site budget for bounded arity and incidence. -/
theorem width_bound (hn : 0 < N)
    (hg : (r₀:ℝ) ≤ (k+2:ℝ)*c₀*Real.sqrt N) :
    (↑(r₀ + 2*slotCount N):ℝ) ≤ widthFactor k c₀ * Real.sqrt N := by
  unfold widthFactor
  push_cast
  linarith only [hg,(slot_range hn).2]

/-- The scale in (40) for a physically scheduled first-order pass.
The proof uses the actual number of local rounds and includes the
controlled fanout cost. -/
theorem parallel_depth {C : ℝ}
    (hn : 0 < N) (hε : 0 < ε) (hm : 0 < m) (hc : m*ε ≤ C)
    (hs : 1 ≤ stepsScale N t ε gap)
    (hg : (r₀:ℝ) ≤ (k+2:ℝ)*c₀*Real.sqrt N)
    (hL : 0 < L) (hl : (L:ℝ) < phaseTarget N 1 t ε gap + 1) :
    (parallelCost m (slotCount N) L r₀:ℝ) ≤ (2+11*widthFactor k c₀)*C*depthScale N t ε gap := by
  have h := parallel_overhead hL m (slotCount N) r₀
  refine le_trans (by exact_mod_cast h : (parallelCost m (slotCount N) L r₀:ℝ) ≤
    phaseCost m L (r₀+2*slotCount N)) ?_
  simpa only [mul_one,show (10:ℝ)+1 = 11 by norm_num] using
    depth_bound hn zero_lt_one hε hm hc hs (width_bound hn hg) hl

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
