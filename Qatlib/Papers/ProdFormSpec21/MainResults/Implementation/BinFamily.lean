/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinUnique
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A binary precision tail of genuine QPE circuits at a unique true nearest bin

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


/-- A fixed, simple-spectrum example with cancellation. The step and count satisfy
the intended orders for arbitrarily large fixed prefactors. The usual lower bound at
an effective nearest bin does not transfer to the true nearest bin just by (36). -/
theorem counterexample (k : ℕ) (hk : 100*cost ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      let m := (2:ℕ)^(2*(n+1))
      let L := k*2^(n+1)
      let t := time m (margin k)
      let δ := t/L
      let ε := 1/(m:ℝ)
      1 ≤ t ∧ t ≤ 4 ∧ 0 < L ∧ (L:ℝ) ≤ k*stepsScale 1 t ε 2 ∧
      0 < δ ∧ δ ≤ stepSizeScale 1 t ε 2/(10*cost) ∧
      ∃ z : Fin m,
        bhmt11CircleDist ((z.val:ℝ)/m) (turns (-t)) < 1/(2*(m:ℝ)) ∧
        (∀ b : Fin m, bhmt11CircleDist ((b.val:ℝ)/m) (turns (-t)) ≤ 1/(2*(m:ℝ)) → b=z) ∧
        ∃ (F : Matrix (Fin 2) (Fin 2) ℂ)
          (f : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
          (r : Fin 2 → ℝ) (j : Fin 2),
          Effective (productStep δ (echoList 8)) F δ ∧ Energies F f r ∧
          t*|r j-1| < ε ∧ 1-‖⟪f j,computational 0⟫_ℂ‖^2 ≤ ε ∧
          MarginalProbLeft (Run 1 (fullWord m δ (echoList 8) L)
            (TensorState (Ket (⟨0,by unfold m; positivity⟩ : Fin m))
              (TensorState (Ket false) (computational 0).ofLp))) {z} <
            ‖⟪f j,computational 0⟫_ℂ‖^2*(4/Real.pi^2) := by
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^(2*(n+1))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
      (show Tendsto (fun n : ℕ => 2*(n+1)) atTop atTop from
        tendsto_atTop_mono (fun n => by change n ≤ 2*(n+1);omega) tendsto_id)
  filter_upwards [ht.eventually (eventually_ge_atTop 4),ht.eventually (displaced hk)] with n hm h
  intro m L t δ ε
  have hh : 0 < m := Nat.two_pow_pos _
  obtain ⟨z,hz⟩ := middle n
  obtain ⟨hp,hb⟩ := margin_range hk
  obtain ⟨hu,hv⟩ := time_bounds hm hp hb
  obtain ⟨hL,hs,hd,_,hc⟩ := step_ok hk hm hu hv (count_relation n k)
  have ha := nearest hm hp hb z hz
  refine ⟨hu,hv,hL,hs,hd,hc,z,ha,fun b => unique hh ha b,?_⟩
  obtain ⟨F,f,r,j,hf,hr,he,ho,hq⟩ := h z hz L (count_relation n k)
  refine ⟨F,f,r,j,hf,hr,he,ho,?_⟩
  rw [GeneralQPE.compiled (echo_layers 8).1 hh]
  exact hq

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
