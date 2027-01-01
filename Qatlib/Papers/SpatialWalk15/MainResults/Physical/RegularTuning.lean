/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Restore
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tuned search on regular graphs with normalized algebraic connectivity

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}

/-- A complete orthonormal diagonalization with the constant vector
on top and a one-sided bound on all the other adjacency levels.
Equivalently the normalized Laplacian gap is at least 1−c. -/
def ConnectedBand (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : ℝ) :=
  G.IsRegularOfDegree k ∧ 0 < k ∧
  ∃ (e : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (i : V) (E : V → ℝ),
    e i = initial V ∧ (∀ j, op (G.adjMatrix ℂ) (e j) = (E j:ℂ) • e j) ∧
    E i = k ∧ ∀ j, j ≠ i → E j/k ≤ c

/-- Apply the affine change to the specified adjacency system. -/
theorem ConnectedBand.held (h : ConnectedBand G k c) (hc : 0 ≤ c) (hl : c < 1) :
    Gap (holding (scaledGraph G k)) (initial V) ((1+c)/2) := by
  obtain ⟨hg,hk,e,i,E,hs,hv,hi,hb⟩ := h
  rw [← hs]
  exact holding_gap e i (fun j => E j/k) (scaled_hermitian G k) (scaled_contraction hg hk)
    (fun j => normalize_level G (hv j) k) (by rw [hi,div_self (by positivity)]) hc hl hb

/-- Finite tuned search in the paper's original, unshifted graph model.
The parameter may depend on the chosen mark. -/
theorem ConnectedBand.tuned (h : ConnectedBand G k c) (hc : 0 ≤ c) (hl : c < 1)
    (i : V) (hn : ρ (Fintype.card V) ≤ 1/2) :
    ∃ a t : ℝ, 1/(1+(1+c)/2) ≤ a ∧ a ≤ 1/(1-(1+c)/2) ∧
      Real.pi/2 ≤ ρ (Fintype.card V)*t ∧ ρ (Fintype.card V)*t ≤ Real.pi/(1-(1+c)/2) ∧
      floorProb ((1+c)/2) - readCost ((1+c)/2)*ρ (Fintype.card V) ≤ hit G i ((a/2)/k) t := by
  have hp := rho_pos (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩))
  obtain ⟨a,t,ha,hb,ht,hu,hv⟩ := (h.held hc hl).search (ket_norm i)
    (by rw [initial_overlap,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]) hp hn
  refine ⟨a,t,ha,hb,ht,hu,?_⟩
  rw [← restore_probability]
  exact hv (-1) (by norm_num)

/-- Positive success in the full class with a common normalized gap.
Both constants in the square-root time bounds are independent of degree,
order, graph, and mark. -/
theorem connected_success (hc : 0 ≤ c) (hl : c < 1) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ),
        ConnectedBand G k c → ∀ i : Fin n, ∃ γ t : ℝ, 0 < γ ∧
        Real.sqrt n ≤ t ∧ t ≤ C*Real.sqrt n ∧ b ≤ hit G i γ t := by
  let d := (1+c)/2
  have hd : 0 ≤ d := by unfold d; positivity
  have hw : d < 1 := by unfold d; linarith
  have hb := (floor_range hd hw).1
  have he : Tendsto (fun n => readCost d*ρ n) atTop (𝓝 0) := by
    simpa using rho_limit.const_mul (readCost d)
  have h₁ := sub_pos.mpr hw
  refine ⟨floorProb d/2,Real.pi/(1-d),by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,he.eventually_le_const (half_pos hb),
    rho_limit.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hn hs hu
  intro G _ k hg i
  obtain ⟨a,t,ha,_,ht,ht',hr⟩ := hg.tuned hc hl i (by simpa using hu)
  rw [Fintype.card_fin] at ht ht' hr
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hk := hg.2.1
  have hsqrt : 0 < Real.sqrt n := by positivity
  rw [ρ,← div_eq_inv_mul,le_div_iff₀ hsqrt] at ht
  rw [ρ,← div_eq_inv_mul,div_le_iff₀ hsqrt] at ht'
  refine ⟨(a/2)/k,t,by positivity,?_,ht',?_⟩
  · exact le_trans (le_mul_of_one_le_left hsqrt.le (by linarith [Real.pi_gt_three])) ht
  exact le_trans (by change floorProb d/2 ≤ floorProb d-readCost d*ρ n; linarith) hr

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
