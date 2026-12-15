/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Spectra.GraphSpectral.SpectralCheeger.ReversibleConductance
public import Qatlib.Concepts.Dynamics.Thermal.QuantumGibbs.FormAlgebra.GraphNormalizedChainConstruction
public import Qatlib.Concepts.Discrete.Spectra.DirichletForm.EnergyIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized graph Laplacian and the lazy random walk

The graph's lazy random walk induces a reversible edge flow. Its Rayleigh quotients on
nonzero, degree-weighted mean-zero functions scale by a factor of two to those of the
normalized Laplacian. Vertices of degree zero are absorbing for the walk, have zero
normalized-Laplacian rows, and have zero stationary mass when the graph has an edge.
The support gap therefore ignores the independent isolated coordinates. An edgeless graph
uses the uniform stationary law and has zero walk energy.
-/

namespace Qatlib.Concepts.GraphSpectral.SpectralCheeger

open scoped BigOperators Matrix
open Qatlib.Concepts.GraphEnergy.ZeroEnergy
open Qatlib.Concepts.GraphStationary.StationaryLaw
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.GraphNormalizedChainConstruction

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph's lazy chain as symmetric stationary edge flow. -/
noncomputable def lazyGraph [Nonempty V] : ReversibleFlow V :=
  ReversibleFlow.ofKernel (stationary G) (kernel G) (stationary_nonneg G) (kernel_nonneg G)
    (kernel_sum G) (detailed_balance G) (stationary_sum G)

/-- The non-lazy graph walk is reversible under the degree law, including the uniform
edgeless fallback. -/
theorem normalized_kernel_reversible (x y : V) :
    stationary G x * normalizedKernel G x y = stationary G y * normalizedKernel G y x := by
  by_cases h : volume G = 0
  · by_cases hxy : x = y
    · subst y
      rfl
    · simp [normalizedKernel, degree_eq_zero_of_volume_eq_zero G h, hxy, Ne.symm hxy]
  · exact normalizedKernel_detailed_balance G h x y

/-- The non-lazy normalized graph walk as symmetric stationary edge flow. -/
noncomputable def normalizedGraph [Nonempty V] : ReversibleFlow V :=
  ReversibleFlow.ofKernel (stationary G) (normalizedKernel G) (stationary_nonneg G)
    (normalizedKernel_nonneg G) (normalizedKernel_row_sum G) (normalized_kernel_reversible G)
    (stationary_sum G)

/-- The non-lazy graph walk preserves the degree law. -/
theorem normalized_kernel_stationary [Nonempty V] (y : V) :
    ∑ x, stationary G x * normalizedKernel G x y = stationary G y :=
  (normalizedGraph G).col_sum y

/-- Lazy-chain pair energy agrees with the public graph Dirichlet form. -/
theorem lazyGraph_energy [Nonempty V] (f : V → ℝ) : (lazyGraph G).energy f = energy G f := by
  rw [(lazyGraph G).energy_eq_second_moment_sub,
    Qatlib.Concepts.DirichletForm.EnergyIdentity.energy_expand]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change stationary G x * kernel G x y * (f x * f y) = _
  ring

/-- Holding contributes zero energy, so the non-lazy energy is twice the lazy energy. -/
theorem normalizedGraph_energy [Nonempty V] (f : V → ℝ) :
    (normalizedGraph G).energy f = 2 * (lazyGraph G).energy f := by
  change (∑ x, ∑ y, stationary G x * normalizedKernel G x y * (f x - f y)^2) / 2 =
    2 * ((∑ x, ∑ y, stationary G x * kernel G x y * (f x - f y)^2) / 2)
  calc
    _ = (∑ x, ∑ y, 2 * (stationary G x * kernel G x y * (f x - f y)^2)) / 2 := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : x = y
      · subst y
        simp
      · rw [kernel_eq_half_add_normalizedKernel G x y, ite_eq_right h, zero_add]
        ring
    _ = _ := by simp_rw [← Finset.mul_sum]; ring

/-- The normalized walk of an edgeless graph has zero Dirichlet energy for every function. -/
theorem normalizedGraph_energy_of_volume_zero [Nonempty V] (h : volume G = 0) (f : V → ℝ) :
    (normalizedGraph G).energy f = 0 := by
  rw [normalizedGraph_energy, lazyGraph_energy, energy_eq_zero_of_volume_zero G h, mul_zero]

/-- An isolated vertex is absorbing and has a zero Laplacian row. In a graph with an edge
it also has zero stationary mass. -/
theorem normalizedGraph_isolated [Nonempty V] {x : V} (hx : degree G x = 0) :
    (∀ y, normalizedKernel G x y = if x = y then 1 else 0) ∧
    (∀ y, normalizedLaplacian G x y = 0) ∧
    (volume G ≠ 0 → (normalizedGraph G).mass x = 0) := by
  refine ⟨fun y => by simp [normalizedKernel, hx],
    isolated_normalizedLaplacian_zero G hx, fun hv => isolated_stationary_zero G hv hx⟩

/-- Degree square roots intertwine the walk generator and the normalized Laplacian.
The equality also holds at isolated vertices under the zero-row and holding conventions. -/
theorem normalizedLaplacian_intertwines (x y : V) :
    normalizedLaplacian G x y * sqrtDegree G y =
      sqrtDegree G x * ((if x = y then 1 else 0) - normalizedKernel G x y) := by
  by_cases hxy : x = y
  · subst y
    by_cases hx : degree G x = 0
    · simp [normalizedLaplacian, normalizedKernel, hx]
    · simp [normalizedLaplacian, normalizedKernel, hx]
  · by_cases ha : G.Adj x y
    · obtain ⟨hx, hy⟩ := degree_pos_of_adj G ha
      have hx' := (sqrtDegree_pos_iff G x).mpr hx
      have hy' := (sqrtDegree_pos_iff G y).mpr hy
      have hd := sqrtDegree_sq G x
      simp [normalizedLaplacian, normalizedAdj, normalizedKernel, ha, hxy, hx.ne']
      rw [← hd]
      field_simp [hx'.ne', hy'.ne']
    · by_cases hx : degree G x = 0 <;>
        simp [normalizedLaplacian, normalizedAdj, normalizedKernel, ha, hxy, hx]

/-- A walk eigenfunction with a nonzero degree scaling gives a normalized-Laplacian
eigenvector with complementary eigenvalue. The norm hypothesis excludes vectors supported
entirely on isolated vertices. -/
theorem normalizedLaplacian_eigenvector (f : V → ℝ) (μ : ℝ)
    (h : ∀ x, ∑ y, normalizedKernel G x y * f y = μ * f x)
    (hn : 0 < ∑ x, (degreeScaled G f x)^2) :
    degreeScaled G f ≠ 0 ∧ ∀ x, (normalizedLaplacian G *ᵥ degreeScaled G f) x =
      (1 - μ) * degreeScaled G f x := by
  refine ⟨?_, ?_⟩
  · intro hz
    simp [hz] at hn
  · intro x
    change ∑ y, normalizedLaplacian G x y * (sqrtDegree G y * f y) =
      (1 - μ) * (sqrtDegree G x * f x)
    calc
      _ = sqrtDegree G x * ∑ y, (((if x = y then 1 else 0) - normalizedKernel G x y) * f y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← mul_assoc, normalizedLaplacian_intertwines G x y, mul_assoc]
      _ = _ := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, h x, ite_mul, one_mul, zero_mul]
        rw [show (∑ y, if x = y then f y else 0) = f x by
          simp [eq_comm (a := x)]]
        ring

/-- The normalized-Laplacian Rayleigh quotients on nonzero degree-scaled vectors orthogonal
to the degree square-root vector. The squared norm is the ordinary Euclidean sum of squares. -/
def normalizedQuotients : Set ℝ := {r | ∃ f : V → ℝ, degreeMeanZero G f ∧
  0 < ∑ x, (degreeScaled G f x)^2 ∧ r = normalizedRayleigh G f}

/-- The non-lazy walk and normalized Laplacian have the same sets of trial Rayleigh quotients.
The Laplacian side uses the Euclidean norm after degree scaling. -/
theorem normalizedQuotients_eq [Nonempty V] (hv : volume G ≠ 0) :
    normalizedQuotients G = (normalizedGraph G).quotients := by
  ext r
  change (∃ f : V → ℝ, degreeMeanZero G f ∧ 0 < ∑ x, (degreeScaled G f x)^2 ∧
    r = normalizedRayleigh G f) ↔ _
  have hvol : 0 < volume G := lt_of_le_of_ne (volume_nonneg G) hv.symm
  have hcenter (f : V → ℝ) : mean G (fun x => f x - mean G f) = 0 := by
    unfold mean
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, stationary_sum, one_mul]
    exact sub_self _
  have hnorm (f : V → ℝ) : variance G f =
      (∑ x, (degreeScaled G (fun y => f y - mean G f) x)^2) / volume G := by
    rw [variance_eq_degree_weighted G hv, degreeScaled_sq_sum]
    ring
  have hvariance (f : V → ℝ) : (normalizedGraph G).variance f = variance G f := rfl
  have hratio (f : V → ℝ) (hp : 0 < variance G f) :
      (normalizedGraph G).energy f / (normalizedGraph G).variance f =
        normalizedRayleigh G (fun x => f x - mean G f) := by
    rw [normalizedGraph_energy, lazyGraph_energy, hvariance, mul_div_assoc,
      energy_eq_half_normalizedRayleigh G hv f hp]
    ring
  constructor
  · rintro ⟨f, hm, hn, rfl⟩
    have hmean := (mean_zero_iff_degree_mean_zero G hv f).mpr hm
    have hshift : (fun x => f x - mean G f) = f := by simp [hmean]
    have hp : 0 < variance G f := by rw [hnorm f, hshift]; exact div_pos hn hvol
    refine ⟨f, hp, ?_⟩
    rw [hratio f hp, hshift]
  · rintro ⟨f, hf, rfl⟩
    have hp : 0 < variance G f := hf
    refine ⟨fun x => f x - mean G f, (mean_zero_iff_degree_mean_zero G hv _).mp (hcenter f), ?_, ?_⟩
    · rw [hnorm] at hp
      exact (div_pos_iff_of_pos_right hvol).mp hp
    · exact hratio f hp

/-- The endpoints of any edge supply an admissible normalized-walk cut. -/
theorem normalizedGraph_cuts_nonempty [Nonempty V] {x y : V} (ha : G.Adj x y) :
    (normalizedGraph G).cuts.Nonempty := by
  obtain ⟨hx, hy⟩ := degree_pos_of_adj G ha
  have hvol : 0 < volume G := hx.trans_le
    (Finset.single_le_sum (fun z _ => degree_nonneg G z) (Finset.mem_univ x))
  apply (normalizedGraph G).cuts_nonempty (G.ne_of_adj ha)
  · change 0 < stationary G x
    simpa [stationary, hvol.ne'] using div_pos hx hvol
  · change 0 < stationary G y
    simpa [stationary, hvol.ne'] using div_pos hy hvol

/-- Both Cheeger bounds for the normalized Laplacian on the positive-degree support,
with conductance measured by the non-lazy graph walk. -/
theorem normalized_cheeger [Nonempty V] (hv : volume G ≠ 0)
    (h : (normalizedGraph G).cuts.Nonempty) :
    (normalizedGraph G).conductance h ^ 2 / 2 ≤ sInf (normalizedQuotients G) ∧
      sInf (normalizedQuotients G) ≤ 2 * (normalizedGraph G).conductance h := by
  rw [normalizedQuotients_eq G hv]
  exact ⟨(normalizedGraph G).cheeger_lower h, (normalizedGraph G).cheeger_upper h⟩

/-- The normalized spectral gap is positive exactly when the positive-degree vertices are mutually
reachable by graph paths. A component consisting of an isolated vertex is ignored. -/
theorem normalizedGraph_gap_pos_iff [Nonempty V] (hv : volume G ≠ 0)
    (h : (normalizedGraph G).cuts.Nonempty) : 0 < sInf (normalizedQuotients G) ↔
      ∀ x y, 0 < degree G x → 0 < degree G y → G.Reachable x y := by
  rw [normalizedQuotients_eq G hv]
  change 0 < (normalizedGraph G).gap ↔ _
  rw [(normalizedGraph G).gap_pos_iff_reachable h]
  have hvol : 0 < volume G := lt_of_le_of_ne (volume_nonneg G) hv.symm
  have hm (x : V) : 0 < (normalizedGraph G).mass x ↔ 0 < degree G x := by
    change 0 < stationary G x ↔ _
    simpa [stationary, hv] using (div_pos_iff_of_pos_right hvol (a := degree G x))
  have hadj (x y : V) (ha : G.Adj x y) : 0 < (normalizedGraph G).weight x y := by
    have hx := (degree_pos_of_adj G ha).1
    have hp : 0 < normalizedKernel G x y := by
      simpa [normalizedKernel, hx.ne', ha] using inv_pos.mpr hx
    exact mul_pos ((hm x).mpr hx) hp
  have hpath {x y : V} (path : Relation.ReflTransGen
      (fun u v => 0 < (normalizedGraph G).weight u v) x y) : G.Reachable x y := by
    induction path with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail u v _ huv ih =>
      by_cases huv' : u = v
      · simpa [huv'] using ih
      · have ha : G.Adj u v := by
          by_contra hn
          change 0 < stationary G u * normalizedKernel G u v at huv
          by_cases hd : degree G u = 0 <;> simp [normalizedKernel, hd, hn, huv'] at huv
        exact ih.trans ha.reachable
  constructor
  · intro hc x y hx hy
    exact hpath (hc x y ((hm x).mpr hx) ((hm y).mpr hy))
  · intro hc x y hx hy
    have hw := hc x y ((hm x).mp hx) ((hm y).mp hy)
    exact Relation.ReflTransGen.mono (fun u v h => hadj u v h) x y
      ((SimpleGraph.reachable_iff_reflTransGen (G := G) x y).mp hw)

end Qatlib.Concepts.GraphSpectral.SpectralCheeger
