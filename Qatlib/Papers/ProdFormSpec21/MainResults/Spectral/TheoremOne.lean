/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EnergyPhases
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full mixed-state leakage estimate with the actual charge and gap
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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
open Qatlib.Foundations.QueryWordCore.Circuit

/-- Theorem 1. The leakage of any supported density matrix
under the ordered physical product is at most 16m h²t²/gap²
for an m-dimensional region. This direct branch needs no
assumption on the distance of effective projectors. -/
theorem theorem_one (hl : ∀ i, (layers i).IsHermitian)
    (he : Energies (∑ i, layers i) e u) (ht : 0 < t) (hb : t*‖∑ i, layers i‖ ≤ 1)
    (hg : 0 < gap) (hs : EnergyGap u J gap)
    (hr : Density R) (hp : trace (R*region e J) = 1) (L : ℕ) :
    let V := step layers t ^ L
    1 - (trace (V*R*Vᴴ*region e J)).re ≤
      (J.card:ℝ)*(4*scale layers t*t/gap)^2 := by
  have hh := (he.evolution t).leakage (by positivity : 0 < t*gap/2)
    (he.phase_separated ht hb hs) (step_unitary hl t) hr hp L
  exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (phase_ratio hl ht hg) 2) (by positivity))

/-- The selected effective projector commutes with the
physical step and the first inequality of Theorem 1 holds.
Under the paper's distance premise the squared projector
distance has exactly the stated rank and gap scaling. -/
theorem effective_projector (hl : ∀ i, (layers i).IsHermitian)
    (he : Energies (∑ i, layers i) e u) (ht : 0 < t) (hg : 0 < gap)
    (hr : Density R) (hp : trace (R*region e J) = 1) :
    ∃ (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (r : Fin D → ℂ),
      Diagonalizes (step layers t) f r ∧ (∀ i, ‖r i‖ = 1) ∧
      let P := region e J
      let Q := region f (cluster (phases u t) r J (t*gap/2))
      Projector Q ∧ step layers t * Q = Q * step layers t ∧
      (‖P-Q‖ < 1 →
        ‖P-Q‖^2 ≤ (J.card:ℝ)*(4*scale layers t*t/gap)^2 ∧
        ∀ L : ℕ, let V := step layers t ^ L
          1 - (trace (V*R*Vᴴ*P)).re ≤ 4*‖P-Q‖^2) := by
  obtain ⟨f,r,hd,h₁⟩ := unitary_basis (step_unitary hl t)
  let K := cluster (phases u t) r J (t*gap/2)
  have hq := region_projector f K
  have hc := hd.commutes K
  refine ⟨f,r,hd,h₁,hq,hc,fun h => ⟨?_,?_⟩⟩
  · have hh := cluster_bound (he.evolution t) hd (by positivity : 0 < t*gap/2) hr hp h
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (phase_ratio hl ht hg) 2) (by positivity))
  exact physical_leakage hr (region_projector _ _) hq hp
    (written layers) (written_hermitian hl) hc h

/-- One certified list, with the mixed-state guarantee and
execution cost for the very same unitary matrix. -/
theorem leakage_circuit (hl : ∀ i, (layers i).IsHermitian)
    (he : Energies (∑ i, layers i) e u) (ht : 0 < t) (hb : t*‖∑ i, layers i‖ ≤ 1)
    (hg : 0 < gap) (hs : EnergyGap u J gap)
    (hr : Density R) (hp : trace (R*region e J) = 1) (L : ℕ) :
    let V := step layers t ^ L
    IsUnitaryCircuit (execution layers t L) ∧ GateCount (execution layers t L) = L*m ∧
    (∀ v, Run 1 (execution layers t L) v = ApplyGate V v) ∧
    1 - (trace (V*R*Vᴴ*region e J)).re ≤
      (J.card:ℝ)*(4*scale layers t*t/gap)^2 := by
  obtain ⟨ha,hb',_,hd⟩ := execution_spec hl t L
  exact ⟨ha,hb',hd,theorem_one hl he ht hb hg hs hr hp L⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
