/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.WalkEvolution
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-!
# The independence number as the terminal spectral maximum

Connect the legal string encoding and its measurement to the graph
independence number and the Hilbert-space energy.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LegalWalk

open Independent
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution (U)

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The occupied vertices of any legal bit string form an independent set. -/
theorem independent_support (x : Legal G) : G.IsIndepSet (support G x) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro i hi j hj _ ha
  have h := x.valid _ _ ha (Finset.mem_filter.mp hi).2
  exact Bool.false_ne_true (h.symm.trans (Finset.mem_filter.mp hj).2)

/-- No measured weight exceeds the independence number. -/
theorem cost_upper (x : Legal G) : cost G x ≤ G.indepNum :=
  Nat.cast_le.mpr (independent_support G x).card_le_indepNum

/-- Every finite independent set has a legal occupation encoding. -/
theorem encodable {s : Finset V} (hs : G.IsIndepSet s) :
    ∃ x : Legal G, support G x = s := by
  classical
  rw [SimpleGraph.isIndepSet_iff] at hs
  let x : Legal G := ⟨fun i => decide (i ∈ s),by
    intro i j hij hi
    simp only [decide_eq_true_eq] at hi
    simp only [decide_eq_false_iff_not]
    exact fun hj => hs hi hj hij.ne hij⟩
  exact ⟨x,by ext i; simp [support,x]⟩

/-- The legal cost Hamiltonian has top energy equal to the independence number. -/
theorem walk_peak : peak (op (driver G)) = G.indepNum := by
  obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨x,hx⟩ := encodable G hs.isIndepSet
  exact table_peak (cost G) (cost_upper G) (i := x) (by rw [cost,hx,hs.card_eq])

/-- The exact energy readout for an arbitrary sequence of legal gates. -/
theorem program_energy {n : ℕ} (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) :
    Adiabatic.energy (op (driver G)) (op (program G n b γ) (vacuum G)) =
      Independent.energy G (state G b γ) := by
  have hv : (vacuum G).ofLp = start G := by
    funext i
    simp [vacuum,start,PiLp.single_apply,Pi.single_apply]
  rw [← Complex.ofReal_re (Independent.energy G _),Independent.energy_eq]
  unfold Adiabatic.energy op
  change RCLike.re ⟪_,_⟫_ℂ = _
  rw [inner_re_symm,EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,
    ofLp_toEuclideanCLM,hv]
  simp only [RCLike.re_to_complex,dotProduct_comm]
  rfl

end LegalWalk

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
