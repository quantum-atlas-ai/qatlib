/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Conversion.SpanProgram.WitnessCosts.LabelledColumns

@[expose] public section

/-!
# Minimum witness costs and worst-case promise bounds

On each feasible input the squared Euclidean witness cost attains a minimum. This includes
negative witnesses: the image of their affine constraint set under full column evaluation
is a finite-dimensional affine subspace, even if the functional itself is nonunique.
The positive and negative budgets maximize these minima on the respective sides of a finite
promise. Their geometric mean is bounded by any pair of uniform witness budgets.

The product convention is used in [AmbainisBalodisIraidsOzolsSmotrovs2013], Definition 3,
with squared moduli for negative column evaluations. A class with no promised inputs
contributes zero to its budget. The geometric mean measures witness cost.

* [Parameterized Quantum Query Complexity of Graph Collision](https://arxiv.org/abs/1305.1021v1)
-/

set_option autoImplicit false

open scoped NNReal

namespace Qatlib.Concepts.SpanPrograms.Program

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A feasible linear fiber attains the least norm of its image in a finite-dimensional
inner product space, by projecting onto the image of the constraint kernel. -/
private theorem exists_minimal_norm_on_fiber {V E C : Type*}
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup C] [Module 𝕜 C]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (F : V →ₗ[𝕜] E) (L : V →ₗ[𝕜] C) (v : V) :
    ∃ u, L u = L v ∧ ∀ w, L w = L v → ‖F u‖ ≤ ‖F w‖ := by
  let K := L.ker.map F
  obtain ⟨p, hp, hmin⟩ :=
    K.exists_norm_eq_iInf_of_complete_subspace K.complete_of_finiteDimensional (-F v)
  obtain ⟨d, hd, rfl⟩ := hp
  have hdist (e : V) : ‖-F v - F e‖ = ‖F (v + e)‖ := by
    rw [map_add, ← norm_neg (F v + F e), neg_add_rev, sub_eq_add_neg, add_comm]
  refine ⟨v + d, by simp [LinearMap.mem_ker.mp hd], fun w hw => ?_⟩
  have he : w - v ∈ L.ker := by simp [LinearMap.mem_ker, hw]
  have hbelow : BddBelow (Set.range fun q : K => ‖-F v - (q : E)‖) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩
  have hle := ciInf_le hbelow
    (⟨F (w - v), ⟨w - v, he, rfl⟩⟩ : K)
  calc
    ‖F (v + d)‖ = ‖-F v - F d‖ := (hdist d).symm
    _ = ⨅ q : K, ‖-F v - (q : E)‖ := hmin
    _ ≤ ‖-F v - F (w - v)‖ := hle
    _ = ‖F w‖ := by rw [hdist, add_comm v (w - v), sub_add_cancel]

variable {B J H : Type*} [Fintype J] [AddCommGroup H] [Module 𝕜 H]

/-- The column-action map from target functionals to the Euclidean space of all column indices. -/
noncomputable def columnAction (P : Program B J H) : (H →ₗ[𝕜] 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 J :=
  (WithLp.linearEquiv 2 𝕜 (J → 𝕜)).symm.toLinearMap.comp
    (LinearMap.pi fun j => LinearMap.applyₗ (R := 𝕜) (P.column j))

/-- A positive witness of least cost exists on every accepted input. -/
theorem exists_minimal_positive_witness {P : Program B J H} {x : B → Bool}
    (hx : P.Accepts (𝕜 := 𝕜) x) :
    ∃ c : J → 𝕜, P.PositiveWitness x c ∧
      ∀ d : J → 𝕜, P.PositiveWitness x d → positiveCost c ≤ positiveCost d := by
  obtain ⟨v, hv⟩ := (P.accepts_iff_exists_positive_witness x).mp hx
  let L := (P.synthesis (𝕜 := 𝕜)).prod (P.unavailableCoefficients x)
  have hiff (c : J → 𝕜) : P.PositiveWitness x c ↔ L c = (P.target, 0) := by
    change (_ ∧ _) ↔ (P.synthesis c, P.unavailableCoefficients x c) = (P.target, 0)
    rw [Prod.mk.injEq]
    exact and_congr_right fun _ =>
      ⟨fun h => funext fun j => h j j.property, fun h j hj => congrFun h ⟨j, hj⟩⟩
  obtain ⟨c, hc, hmin⟩ :=
    exists_minimal_norm_on_fiber (WithLp.linearEquiv 2 𝕜 (J → 𝕜)).symm.toLinearMap L v
  have hv' := (hiff v).mp hv
  refine ⟨c, (hiff c).mpr (hc.trans hv'), fun d hd => ?_⟩
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (hmin d ((hiff d).mp hd |>.trans hv'.symm))

/-- A negative witness of least full column-action cost exists on every rejected input. -/
theorem exists_minimal_negative_witness {P : Program B J H} {x : B → Bool}
    (hx : ¬ P.Accepts (𝕜 := 𝕜) x) :
    ∃ ω : H →ₗ[𝕜] 𝕜, P.NegativeWitness x ω ∧
      ∀ ψ : H →ₗ[𝕜] 𝕜, P.NegativeWitness x ψ → P.negativeCost ω ≤ P.negativeCost ψ := by
  obtain ⟨v, hv⟩ := exists_negative_witness_of_not_accepts hx
  let L : (H →ₗ[𝕜] 𝕜) →ₗ[𝕜] 𝕜 × ({j // P.Available x j} → 𝕜) :=
    (LinearMap.applyₗ (R := 𝕜) P.target).prod
      (LinearMap.pi fun j => LinearMap.applyₗ (R := 𝕜) (P.column j))
  have hiff (ω : H →ₗ[𝕜] 𝕜) : P.NegativeWitness x ω ↔ L ω = (1, 0) := by
    change (_ ∧ _) ↔ (ω P.target, fun j : {j // P.Available x j} => ω (P.column j)) = (1, 0)
    rw [Prod.mk.injEq]
    exact and_congr_right fun _ =>
      ⟨fun h => funext fun j => h j j.property, fun h j hj => congrFun h ⟨j, hj⟩⟩
  obtain ⟨ω, hω, hmin⟩ := exists_minimal_norm_on_fiber P.columnAction L v
  have hv' := (hiff v).mp hv
  refine ⟨ω, (hiff ω).mpr (hω.trans hv'), fun ψ hψ => ?_⟩
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (hmin ψ ((hiff ψ).mp hψ |>.trans hv'.symm))

/-- The least squared positive cost on an accepted input, extended by zero on rejection. -/
noncomputable def minimumPositiveCost (P : Program B J H) (x : B → Bool) : ℝ≥0 :=
  sInf {r | ∃ c : J → 𝕜, P.PositiveWitness x c ∧ (r : ℝ) = positiveCost c}

/-- The least squared negative cost on a rejected input, extended by zero on acceptance. -/
noncomputable def minimumNegativeCost (P : Program B J H) (x : B → Bool) : ℝ≥0 :=
  sInf {r | ∃ ω : H →ₗ[𝕜] 𝕜, P.NegativeWitness x ω ∧ (r : ℝ) = P.negativeCost ω}

/-- The positive minimum is attained on every accepted input. -/
theorem minimum_positive_cost_attained {P : Program B J H} {x : B → Bool}
    (hx : P.Accepts (𝕜 := 𝕜) x) :
    ∃ c : J → 𝕜, P.PositiveWitness x c ∧ (P.minimumPositiveCost (𝕜 := 𝕜) x : ℝ) =
      positiveCost c := by
  obtain ⟨c, hc, hmin⟩ := exists_minimal_positive_witness hx
  let r : ℝ≥0 := ⟨positiveCost c, sq_nonneg _⟩
  have h : IsLeast {s : ℝ≥0 | ∃ d : J → 𝕜, P.PositiveWitness x d ∧
      (s : ℝ) = positiveCost d} r := by
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro s ⟨d, hd, hs⟩
    exact NNReal.coe_le_coe.mp (hs.symm ▸ hmin d hd)
  exact ⟨c, hc, congrArg NNReal.toReal h.csInf_eq⟩

/-- The negative minimum is attained on every rejected input. -/
theorem minimum_negative_cost_attained {P : Program B J H} {x : B → Bool}
    (hx : ¬ P.Accepts (𝕜 := 𝕜) x) :
    ∃ ω : H →ₗ[𝕜] 𝕜, P.NegativeWitness x ω ∧ (P.minimumNegativeCost (𝕜 := 𝕜) x : ℝ) =
      P.negativeCost ω := by
  obtain ⟨ω, hω, hmin⟩ := exists_minimal_negative_witness hx
  let r : ℝ≥0 := ⟨P.negativeCost ω, sq_nonneg _⟩
  have h : IsLeast {s : ℝ≥0 | ∃ ψ : H →ₗ[𝕜] 𝕜, P.NegativeWitness x ψ ∧
      (s : ℝ) = P.negativeCost ψ} r := by
    refine ⟨⟨ω, hω, rfl⟩, ?_⟩
    rintro s ⟨ψ, hψ, hs⟩
    exact NNReal.coe_le_coe.mp (hs.symm ▸ hmin ψ hψ)
  exact ⟨ω, hω, congrArg NNReal.toReal h.csInf_eq⟩

/-- A feasible positive witness upper-bounds the pointwise minimum. -/
theorem minimum_positive_cost_le {P : Program B J H} {x : B → Bool}
    {c : J → 𝕜} (hc : P.PositiveWitness x c) :
    (P.minimumPositiveCost (𝕜 := 𝕜) x : ℝ) ≤ positiveCost c := by
  let r : ℝ≥0 := ⟨positiveCost c, sq_nonneg _⟩
  change (P.minimumPositiveCost (𝕜 := 𝕜) x : ℝ) ≤ (r : ℝ)
  apply NNReal.coe_le_coe.mpr
  unfold minimumPositiveCost
  exact csInf_le (OrderBot.bddBelow _) ⟨c, hc, rfl⟩

/-- A feasible negative witness upper-bounds the pointwise minimum. -/
theorem minimum_negative_cost_le {P : Program B J H} {x : B → Bool}
    {ω : H →ₗ[𝕜] 𝕜} (hω : P.NegativeWitness x ω) :
    (P.minimumNegativeCost (𝕜 := 𝕜) x : ℝ) ≤ P.negativeCost ω := by
  let r : ℝ≥0 := ⟨P.negativeCost ω, sq_nonneg _⟩
  change (P.minimumNegativeCost (𝕜 := 𝕜) x : ℝ) ≤ (r : ℝ)
  apply NNReal.coe_le_coe.mpr
  unfold minimumNegativeCost
  exact csInf_le (OrderBot.bddBelow _) ⟨ω, hω, rfl⟩

/-- The largest minimum positive cost on accepted inputs in the finite promise. -/
noncomputable def positiveBudget (P : Program B J H) (D : Finset (B → Bool)) : ℝ≥0 := by
  classical
  exact (D.filter (P.Accepts (𝕜 := 𝕜))).sup (P.minimumPositiveCost (𝕜 := 𝕜))

/-- The largest minimum negative cost on rejected inputs in the finite promise. -/
noncomputable def negativeBudget (P : Program B J H) (D : Finset (B → Bool)) : ℝ≥0 := by
  classical
  exact (D.filter fun x => ¬ P.Accepts (𝕜 := 𝕜) x).sup (P.minimumNegativeCost (𝕜 := 𝕜))

/-- The geometric mean of the positive and negative worst-case squared costs. -/
noncomputable def witnessSize (P : Program B J H) (D : Finset (B → Bool)) : ℝ :=
  Real.sqrt ((P.positiveBudget (𝕜 := 𝕜) D : ℝ) * P.negativeBudget (𝕜 := 𝕜) D)

/-- Uniform witness bounds, with budgets fixed before choosing a promised input,
bound the geometric mean of the worst-case minimum costs. -/
theorem witness_size_le_of_uniform_witnesses (P : Program B J H) (D : Finset (B → Bool))
    (Wplus Wminus : ℝ≥0)
    (hplus : ∀ x ∈ D, P.Accepts (𝕜 := 𝕜) x →
      ∃ c : J → 𝕜, P.PositiveWitness x c ∧ positiveCost c ≤ Wplus)
    (hminus : ∀ x ∈ D, ¬ P.Accepts (𝕜 := 𝕜) x →
      ∃ ω : H →ₗ[𝕜] 𝕜, P.NegativeWitness x ω ∧ P.negativeCost ω ≤ Wminus) :
    P.witnessSize (𝕜 := 𝕜) D ≤ Real.sqrt ((Wplus : ℝ) * Wminus) := by
  classical
  have hp : P.positiveBudget (𝕜 := 𝕜) D ≤ Wplus := by
    unfold positiveBudget
    apply Finset.sup_le
    intro x hx
    obtain ⟨c, hc, hcost⟩ := hplus x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    exact NNReal.coe_le_coe.mp ((minimum_positive_cost_le hc).trans hcost)
  have hn : P.negativeBudget (𝕜 := 𝕜) D ≤ Wminus := by
    unfold negativeBudget
    apply Finset.sup_le
    intro x hx
    obtain ⟨ω, hω, hcost⟩ := hminus x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    exact NNReal.coe_le_coe.mp ((minimum_negative_cost_le hω).trans hcost)
  unfold witnessSize
  exact Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (mul_le_mul' hp hn))

/-- Any finite promise containing both an accepted and a rejected input has witness size
at least one. The proof uses the attained minima before taking the two maxima. -/
theorem one_le_witness_size {P : Program B J H} {D : Finset (B → Bool)} {x y : B → Bool}
    (hxD : x ∈ D) (hyD : y ∈ D) (hx : P.Accepts (𝕜 := 𝕜) x)
    (hy : ¬ P.Accepts (𝕜 := 𝕜) y) : 1 ≤ P.witnessSize (𝕜 := 𝕜) D := by
  classical
  obtain ⟨c, hc, hpc⟩ := minimum_positive_cost_attained hx
  obtain ⟨ω, hω, hnω⟩ := minimum_negative_cost_attained hy
  have hp : P.minimumPositiveCost (𝕜 := 𝕜) x ≤ P.positiveBudget (𝕜 := 𝕜) D :=
    Finset.le_sup (Finset.mem_filter.mpr ⟨hxD, hx⟩)
  have hn : P.minimumNegativeCost (𝕜 := 𝕜) y ≤ P.negativeBudget (𝕜 := 𝕜) D :=
    Finset.le_sup (Finset.mem_filter.mpr ⟨hyD, hy⟩)
  have hprod := one_le_cost_product hc hω
  rw [← hpc, ← hnω] at hprod
  unfold witnessSize
  simpa only [Real.sqrt_one, NNReal.coe_mul] using
    Real.sqrt_le_sqrt (hprod.trans (NNReal.coe_le_coe.mpr (mul_le_mul' hp hn)))

end Qatlib.Concepts.SpanPrograms.Program
