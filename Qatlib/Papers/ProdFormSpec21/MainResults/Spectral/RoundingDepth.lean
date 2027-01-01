/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rounding and the depth regime of the phase-estimation bound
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


/-- A phase scale with Nt≥1 automatically absorbs the integer
rounding in the source bound when ε≤t. -/
theorem scale_from_time (hn : 1 ≤ N*t) (hε : 0 < ε) (he : ε ≤ t) (gap : ℝ) :
    1 ≤ stepsScale N t ε gap := by
  have ht := hε.trans_le he
  have hs : t ≤ Real.sqrt (t^3/ε) := by
    rw [Real.le_sqrt ht.le (by positivity),le_div_iff₀ hε]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg t)).trans_eq (by ring)
  have hh := hn.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N))
  exact one_le_mul_of_one_le_of_one_le hh (le_max_left _ _)

/-- The order-one eigenphase regime of page 6 supplies the
rounding condition at unit incidence strength. -/
theorem scale_from_energy (hs : Supported op sites us)
    (hu : ∀ j, strength op sites j us ≤ 1)
    (he : Energies (us.map op).sum e u) (hε : 0 < ε)
    (hh : ε ≤ t) (hphase : 1 ≤ |u i| * t) (gap : ℝ) :
    1 ≤ stepsScale N t ε gap := by
  have hb : |u i| ≤ N := by
    refine (he.bounded i).trans ((charge_sum hs).trans
      ((Finset.sum_le_sum (fun j _ => hu j)).trans_eq ?_))
    simp
  exact scale_from_time (hphase.trans (mul_le_mul_of_nonneg_right hb (hε.le.trans hh))) hε hh gap

/-- Depth for arbitrary normalization K and an explicit bound
on the number of disjoint rounds per first-order segment. -/
theorem scheduled_depth (hn : 0 < N) (hk : 0 < K₀)
    (hε : 0 < ε) (hm : 0 < m) (hc : m*ε ≤ C₀) (hs : 1 ≤ stepsScale N t ε gap)
    (hr : (r₀:ℝ) ≤ R₀'*Real.sqrt N) (hL : 0 < L)
    (hl : (L:ℝ) < phaseTarget N K₀ t ε gap + 1) :
    (parallelCost m (slotCount N) L r₀:ℝ) ≤
      (2+(10*K₀+1)*(R₀'+4))*C₀*depthScale N t ε gap := by
  have hw : (↑(r₀+2*slotCount N):ℝ) ≤ (R₀'+4)*Real.sqrt N := by
    push_cast
    linarith only [hr,(slot_range hn).2]
  have hh := parallel_overhead hL m (slotCount N) r₀
  exact le_trans (by exact_mod_cast hh : (parallelCost m (slotCount N) L r₀:ℝ) ≤
    phaseCost m L (r₀+2*slotCount N)) (depth_bound hn hk hε hm hc hs hw hl)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
