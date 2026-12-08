/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryOutcome

@[expose] public section

/-!
# Output guarantee for the geometrical shape measurement

Theorem 4.1 and §4.5 of [AharonovEtAl2007Adiabatic] use
identity padding to read the circuit output with high
probability, while preserving its quantum information.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexOrder
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A positive accepted branch produces a logical density matrix of trace one. -/
theorem geometry_outcome_density {n R : ℕ} (k : Fin (clockLength n R + 1))
    (ψ : Vector (Basis n R)) (hp : 0 < normSq (geometryAcceptVector k ψ)) :
    IsDensityMatrix (geometryOutcome k ψ) := by
  let u := geometryPostselect k ψ
  have hu : normSq u = 1 := geometry_postselect_normalized k ψ hp
  have hP : (ketDensity u).PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
  change IsDensityMatrix (ketDensity u).traceRight
  refine ⟨hP.traceRight.isHermitian, hP.traceRight.re_dotProduct_nonneg, ?_⟩
  rw [Matrix.traceRight_trace]
  change (Matrix.vecMulVec u (star u)).trace = 1
  rw [Matrix.trace_vecMulVec]
  have hInner : u ⬝ᵥ (star u) = (normSq u : ℂ) := by
    unfold dotProduct normSq
    simp only [Complex.ofReal_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, mul_comm]
  rw [hInner, hu, Complex.ofReal_one]

/-- Sufficient padding and a nearby physical history give high acceptance and accurate conditional output. -/
theorem geometry_padded_output {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    let P := ⌈(R : ℝ) / (ε / 4)⌉₊
    let k : Fin (clockLength n (R + P) + 1) := ⟨clockLength n R, by
      rw [ArrangedCircuit.padded_length]
      omega⟩
    ∀ ψ : Vector (Basis n (R + P)), PhaseClose ψ (geometryHistory hn (C.padRounds P)) (ε / 8) →
      0 < normSq (geometryAcceptVector k ψ) ∧
      1 - ε ≤ normSq (geometryAcceptVector k ψ) ∧
      IsDensityMatrix (geometryOutcome k ψ) ∧
      StateClose (geometryOutcome k ψ) (C.logicalHistory (clockLength n R) (fun _ => 0)) ε := by
  intro hn P k ψ hψ
  let η := geometryHistory hn (C.padRounds P)
  have hM : 1 ≤ clockLength n (R + P) := by rw [ArrangedCircuit.padded_length]; omega
  have hη : IsNormalized η := (geometry_legal_final_ground h hM (C.padRounds P)).2.2
  have hIdeal : 1 - ε / 4 ≤ normSq (geometryAcceptVector k η) := by
    rw [geometry_accept_branch_sum hn]
    exact geometry_padding_success hn C (ε / 4) (by positivity)
  have hProbPos : 0 < normSq (geometryAcceptVector k η) := by linarith only [hIdeal, hε']
  have hHalf : 1 / 2 ≤ Real.sqrt (normSq (geometryAcceptVector k η)) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hIdeal, hε']
  have hGap : ε / 8 < Real.sqrt (normSq (geometryAcceptVector k η)) := by linarith only [hHalf, hε']
  obtain ⟨z, hz, hPrep⟩ := hψ
  obtain ⟨hPos, hProb, hErr⟩ := geometry_postselect_stability hn k (z • ψ) η hη (ε / 8)
    (by positivity) (by linarith only [hε']) hPrep hGap
  have hErr' : l2Dist (geometryPostselect k (z • ψ)) (geometryPostselect k η) ≤ ε := by
    refine hErr.trans ((div_le_iff₀ (Real.sqrt_pos.2 hProbPos)).2 ?_)
    have hM := mul_le_mul_of_nonneg_right hHalf hε.le
    nlinarith only [hM, hε]
  have hOut := geometry_outcome_close _ _ (geometry_postselect_normalized k (z • ψ) hPos)
    (geometry_postselect_normalized k η hProbPos) _
    (geometry_ideal_outcome hn C P k rfl hProbPos) ε hErr'
  change StateClose (geometryOutcome k (z • ψ)) _ ε at hOut
  rw [geometry_outcome_phase k ψ z hz] at hOut
  rw [geometry_accept_phase k ψ z hz] at hPos hProb
  exact ⟨hPos, by linarith only [hProb, hIdeal, hε], geometry_outcome_density k ψ hPos, hOut⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
