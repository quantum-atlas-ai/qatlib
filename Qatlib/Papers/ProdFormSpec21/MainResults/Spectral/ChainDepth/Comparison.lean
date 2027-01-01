/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact and approximate depth questions on the same family

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU

/-- Even on these chains the signed replacement measures the specified level
to the requested resolution with a depth coefficient uniform in both parameters. -/
theorem shallow (σ : Fin D ≃ (Fin (n+1) → Bool)) (hn : 0 < n) (hr : 2 < 2^r) :
    ∃ (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (p : Fin D → ℝ) (i : Fin D)
        (qs : List (List (Fin n × ℝ))) (L : ℕ),
      Energies (total σ) e p ∧ p i = 1 ∧ EnergyGap p {i} 1 ∧
      Cancels (labelledLayers (bond σ) (sweep n)) (e i) ∧
      0 < L ∧ (L:ℝ) < phaseTarget (n+1) (Reschedule.factor 2 2 8) 1 (1/(2^r:ℝ)) 1 + 1 ∧
      let xs := labelledLayers (Reschedule.pulse (bond σ)) qs
      let rows := phaseRows (slotCount (n+1)) (2^r) (Reschedule.pulse (bond σ)) (1/L) qs L
      ‖productStep (1/L) xs ^ L - productStep (1/L)
        (labelledLayers (bond σ) (sweep n)) ^ L‖ ≤ 3*(1/(2^r:ℝ))/50 ∧
      Schedule σ (Reschedule.pulse (bond σ)) (Reschedule.area ends) (1/L) rows
        (parallelCost (2^r) (slotCount (n+1)) L qs.length)
        (parallelCost (2^r) (slotCount (n+1)) L qs.flatten.length) ∧
      (rows.length:ℝ) ≤ (2+(10*Reschedule.factor 2 2 8+1)*(Reschedule.rowFactor 2 2+4))*
        depthScale (n+1) 1 (1/(2^r:ℝ)) 1 ∧
      MeasuredLevel xs 1 (1/(2^r:ℝ)) 1 (p i) L (e i)
        (Run 1 rows.flatten (phaseInput (slotCount (n+1)) (Nat.two_pow_pos r) (e i).ofLp)) := by
  obtain ⟨e, p, i, he, hp, _, hg, hc⟩ := eligible σ hn
  have hm : 1 ≤ (2^r:ℝ) := by exact_mod_cast Nat.two_pow_pos r
  have ha : 1/(2^r:ℝ) ≤ 1 := by rwa [div_le_iff₀ (by positivity), one_mul]
  have hb : (2^r:ℝ)*(1/(2^r:ℝ)) ≤ 1 := by field_simp; exact le_rfl
  have hs : 1 ≤ stepsScale (↑(n+1)) 1 (1/(2^r:ℝ)) 1 := by
    have hx := grid_scale (n+1) (2^r)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hx
    rw [hx]
    exact one_le_mul_of_one_le_of_one_le (by simp) (Real.one_le_sqrt.mpr hm)
  obtain ⟨qs, L, hL, hq, h₁, h₂, h₃, h₄⟩ :=
    Reschedule.depth (Nat.succ_pos n) (by norm_num : (0:ℝ) < 8) one_pos
      (by positivity) ha hr hb hs (supported σ _) (chain_rms σ)
      (fun b _ => bond_hermitian σ b) (fun b _ => bond_local σ b)
      (fun b _ => ⟨(ends_size b).1, (ends_size b).2.le⟩) degree he hg hc
  rw [mul_one] at h₃
  exact ⟨e, p, i, qs, L, he, hp, hg, hc, hL, hq, h₁, h₂, h₃, h₄⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
