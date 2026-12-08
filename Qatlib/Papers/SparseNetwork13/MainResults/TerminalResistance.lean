/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Qatlib.Papers.SparseNetwork13.MainResults.ElectricalFlow.EnergyMinimality
public import Qatlib.Papers.SparseNetwork13.MainResults.Spectral.LaplacianEnergy

@[expose] public section

/-!
# Terminal resistance from a finite network

[Wang2017Networks], Section 2.3, identifies the voltage drop of a unit terminal current
with the least feasible flow energy. The weighted incidence factorization guarantees a
potential for every feasible current. A path between the terminals supplies feasibility,
so the voltage and variational characterizations apply without a supplied solution of the
Laplacian equation. A feasible flow and any trial potential also give a two-sided certificate
for the resistance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SparseNetwork13.MainResults

open Matrix
open Qatlib.Papers.SparseNetwork13.MainResults.Model
open Qatlib.Papers.SparseNetwork13.MainResults.Spectral
open Qatlib.Papers.SparseNetwork13.MainResults.ElectricalFlow

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A path using edges in either direction connects the two vertices. -/
def JoinedByEdges (G : ElecNetwork V E) (s t : V) : Prop :=
  Relation.EqvGen (fun x y => ∃ e, G.tail e = x ∧ G.head e = y) s t

/-- Unit current injected at `s` and withdrawn at `t`. -/
def terminalCurrent (s t : V) : V → ℝ :=
  Pi.single s 1 - Pi.single t 1

omit [Fintype V] in
/-- Connected terminals admit a signed unit flow with the required net current. -/
theorem terminal_current_feasible (G : ElecNetwork V E) {s t : V} (h : JoinedByEdges G s t) :
    ∃ f : E → ℝ, incident G *ᵥ f = terminalCurrent s t := by
  induction h with
  | rel x y h =>
      obtain ⟨e, rfl, rfl⟩ := h
      refine ⟨Pi.single e 1, ?_⟩
      rw [Matrix.mulVec_single_one]
      funext v
      by_cases ht : v = G.tail e
      · subst v
        simp [Matrix.col, incident, terminalCurrent, Ne.symm (G.nonloop e)]
      · by_cases hh : v = G.head e
        · subst v
          simp [Matrix.col, incident, terminalCurrent, G.nonloop e]
        · simp [Matrix.col, incident, terminalCurrent, ht, hh]
  | refl x =>
      exact ⟨0, by simp [terminalCurrent]⟩
  | symm x y _ ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨-f, by rw [Matrix.mulVec_neg, hf, terminalCurrent, terminalCurrent, neg_sub]⟩
  | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨f, hf⟩ := ih₁
      obtain ⟨g, hg⟩ := ih₂
      exact ⟨f + g, by rw [Matrix.mulVec_add, hf, hg]; simp [terminalCurrent]⟩

/-- Every current in the image of the incidence matrix has a Laplacian potential. -/
theorem exists_potential_of_feasible_flow (G : ElecNetwork V E) (f : E → ℝ) :
    ∃ v : V → ℝ, laplacian G *ᵥ v = incident G *ᵥ f := by
  let D : Matrix E E ℝ := Matrix.diagonal (fun e => Real.sqrt (G.w e))
  let M := incident G * D
  let A := M.toEuclideanLin
  have hD : D * Dᵀ = weightMatrix G := by
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, weightMatrix]
    congr 1
    funext e
    simpa only [pow_two] using Real.sq_sqrt (G.w_pos e).le
  have hM : M * Mᵀ = laplacian G := by
    dsimp only [M]
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (incident G), hD]
    rfl
  have hA : A.adjoint = Mᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
  let i : EuclideanSpace ℝ V := WithLp.toLp 2 (incident G *ᵥ f)
  have hi : i ∈ A.range := by
    refine ⟨WithLp.toLp 2 (fun e => f e / Real.sqrt (G.w e)), ?_⟩
    apply WithLp.ofLp_injective 2
    change M *ᵥ (fun e => f e / Real.sqrt (G.w e)) = incident G *ᵥ f
    rw [← Matrix.mulVec_mulVec]
    congr 1
    funext e
    rw [show D = Matrix.diagonal (fun e => Real.sqrt (G.w e)) from rfl,
      Matrix.mulVec_diagonal]
    field_simp [(Real.sqrt_pos.mpr (G.w_pos e)).ne']
  rw [← A.range_self_comp_adjoint] at hi
  obtain ⟨v, hv⟩ := hi
  refine ⟨v.ofLp, ?_⟩
  rw [LinearMap.comp_apply, hA] at hv
  have h := congrArg (fun w : EuclideanSpace ℝ V => w.ofLp) hv
  change M *ᵥ (Mᵀ *ᵥ v.ofLp) = incident G *ᵥ f at h
  rwa [Matrix.mulVec_mulVec, hM] at h

/-- The effective resistance is the infimum of the dissipated energies of terminal flows.
For joined terminals the infimum is attained. -/
def terminalResistance (G : ElecNetwork V E) (s t : V) : ℝ :=
  sInf {r : ℝ | ∃ f : E → ℝ, incident G *ᵥ f = terminalCurrent s t ∧ energy G f = r}

/-- The dissipated energy of a potential-induced flow is its Laplacian quadratic form. -/
theorem flow_energy_eq_potential_pairing (G : ElecNetwork V E) (v : V → ℝ) :
    energy G (flowFromPotential G v) = v ⬝ᵥ (laplacian G *ᵥ v) := by
  rw [laplacian_quadratic_eq, energy]
  apply Finset.sum_congr rfl
  intro e _
  rw [flowFromPotential_apply]
  field_simp [(G.w_pos e).ne']

/-- For joined terminals, a Laplacian potential exists and its voltage drop equals the energy of
the induced flow and the effective resistance in [Wang2017Networks], Equation (25). -/
theorem terminal_resistance_attained (G : ElecNetwork V E) {s t : V} (h : JoinedByEdges G s t) :
    ∃ v : V → ℝ, laplacian G *ᵥ v = terminalCurrent s t ∧
      terminalResistance G s t = energy G (flowFromPotential G v) ∧
      terminalResistance G s t = v s - v t := by
  obtain ⟨f, hf⟩ := terminal_current_feasible G h
  obtain ⟨v, hv⟩ := exists_potential_of_feasible_flow G f
  rw [hf] at hv
  have hleast : IsLeast {r : ℝ |
      ∃ g : E → ℝ, incident G *ᵥ g = terminalCurrent s t ∧ energy G g = r}
      (energy G (flowFromPotential G v)) := by
    refine ⟨⟨flowFromPotential G v, incident_mulVec_flow_of_laplacian G v hv, rfl⟩, ?_⟩
    rintro r ⟨g, hg, rfl⟩
    exact lemma2_energy_minimal G (terminalCurrent s t) v hv g hg
  have hR : terminalResistance G s t = energy G (flowFromPotential G v) := hleast.csInf_eq
  refine ⟨v, hv, hR, ?_⟩
  rw [hR, flow_energy_eq_potential_pairing, hv, terminalCurrent, dotProduct_sub,
    dotProduct_single_one, dotProduct_single_one]

/-- A feasible terminal flow gives an upper bound, and a trial potential gives a lower bound
through twice its voltage drop minus its Laplacian energy. -/
theorem terminal_resistance_certificate (G : ElecNetwork V E) {s t : V}
    (h : JoinedByEdges G s t) (u : V → ℝ) (f : E → ℝ)
    (hf : incident G *ᵥ f = terminalCurrent s t) :
    2 * (u s - u t) - u ⬝ᵥ (laplacian G *ᵥ u) ≤ terminalResistance G s t ∧
      terminalResistance G s t ≤ energy G f := by
  obtain ⟨v, hv, hR, _⟩ := terminal_resistance_attained G h
  refine ⟨?_, hR.trans_le (lemma2_energy_minimal G (terminalCurrent s t) v hv f hf)⟩
  have hflow := incident_mulVec_flow_of_laplacian G v hv
  have hpair :
      (∑ e, (u (G.tail e) - u (G.head e)) * flowFromPotential G v e) = u s - u t := by
    calc
      _ = u ⬝ᵥ (incident G *ᵥ flowFromPotential G v) := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
        simp only [dotProduct, incident_transpose_mulVec_apply]
      _ = _ := by rw [hflow, terminalCurrent, dotProduct_sub, dotProduct_single_one,
        dotProduct_single_one]
  rw [hR, laplacian_quadratic_eq, ← hpair, Finset.mul_sum, ← Finset.sum_sub_distrib, energy]
  apply Finset.sum_le_sum
  intro e _
  apply (le_div_iff₀ (G.w_pos e)).2
  nlinarith [sq_nonneg (flowFromPotential G v e - G.w e * (u (G.tail e) - u (G.head e)))]

/-- If the computed upper certificate is within a factor `1 + ε` of the lower certificate,
its energy is a certified multiplicative approximation of the terminal resistance. -/
theorem terminal_resistance_relative_certificate (G : ElecNetwork V E) {s t : V}
    (h : JoinedByEdges G s t) (u : V → ℝ) (f : E → ℝ)
    (hf : incident G *ᵥ f = terminalCurrent s t) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : energy G f ≤ (1 + ε) * (2 * (u s - u t) - u ⬝ᵥ (laplacian G *ᵥ u))) :
    terminalResistance G s t ≤ energy G f ∧
      energy G f ≤ (1 + ε) * terminalResistance G s t := by
  obtain ⟨hlower, hupper⟩ := terminal_resistance_certificate G h u f hf
  exact ⟨hupper, hclose.trans (mul_le_mul_of_nonneg_left hlower (by positivity))⟩

end Qatlib.Papers.SparseNetwork13.MainResults
