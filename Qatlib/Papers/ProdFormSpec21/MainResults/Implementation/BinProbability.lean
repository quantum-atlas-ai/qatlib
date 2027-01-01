/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A bound for the actual mass at a fixed displaced label on a superposed input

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


/-- The other spectral lines together have at most their total input probability.
This applies even if they all point at the selected label. -/
theorem mixture (he : Energies F e u) (hv : ‖v‖ = 1) (hm : 0 < m)
    (z : Fin m) (t : ℝ) (i : Fin D)
    (h : ‖qpeKernel m (turns (-t*u i)) z‖^2 ≤ cap β) :
    MarginalProbLeft (qpeOutput m (HamiltonianEvolution F t) v.ofLp) {z} ≤
      ‖⟪e i,v⟫_ℂ‖^2*cap β + (1-‖⟪e i,v⟫_ℂ‖^2) := by
  let p := fun j => ‖⟪e j,v⟫_ℂ‖^2
  have ht : ∑ j, p j = 1 := by unfold p; rw [e.sum_sq_norm_inner_right,hv,one_pow]
  have hx : ∑ j ∈ Finset.univ.erase i, p j = 1-p i := by
    rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ _),ht]
  rw [phase_marginal he t v hm,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    (le_trans (Finset.sum_le_sum ?_) hx.le)
  intro j _
  have hc := pow_le_pow_left₀ (norm_nonneg _) (contraction hm (turns (-t*u j)) z) 2
  rw [one_pow] at hc
  exact mul_le_of_le_one_right (sq_nonneg _) hc

/-- For sufficiently many bins the leakage cannot fill the strict gap between
the cap and the usual success coefficient. -/
theorem strict_mass (hb : 0 < β) :
    ∀ᶠ m : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → 1-p ≤ 1/(m:ℝ) →
      p*cap β+(1-p) < p*(4/Real.pi^2) := by
  let d := 4/Real.pi^2-cap β
  have hd : 0 < d := sub_pos.mpr (cap_lt hb)
  obtain ⟨n,hn⟩ := exists_nat_gt (2+2/d)
  filter_upwards [eventually_ge_atTop n] with m hm
  have hs := hn.trans_le (Nat.cast_le.mpr hm)
  have hx : (2:ℝ) < m := by linarith only [hs,show 0 < 2/d by positivity]
  have hy : 2/d < (m:ℝ) := by linarith
  have h₀ : 0 < (m:ℝ) := by linarith
  have hu : 1/(m:ℝ) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) hx
  have hv : 1/(m:ℝ) < d/2 := by rw [div_lt_div_iff₀ h₀ (by norm_num)];linarith [(div_lt_iff₀ hd).mp hy]
  intro p _ hp
  have hh : 1/2 < p := by linarith
  have he := mul_lt_mul_of_pos_right hh hd
  unfold d at he hv
  linarith only [he,hv,hp]

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
