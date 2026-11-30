/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Witnesses for finite labelled span programs

A column has an independent index and an optional Boolean input label. Repeated labels and
repeated vectors retain distinct coefficient coordinates. Positive witnesses synthesize the
target using available columns. Negative witnesses are linear functionals normalized on the
target and vanishing on available columns. Their cost measures their action on the entire
column family.

The witness constructions in [GavinskyIto2012], Lemma 7, and
[WangTreeDetection2013], Lemma 1 motivate this model. The field may be real or complex.
The positive norm includes free coefficients, so it also bounds conventions that charge
only conditional coefficients. Query algorithms and input-dependent weights are separate
from this linear-algebraic model.

* [Graph collision](https://arxiv.org/abs/1204.1527v1)
* [Tree detection](https://arxiv.org/abs/1309.7713v3)
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Concepts.SpanPrograms

/-- A target and a family of columns, with `none` labelling an always available column. -/
structure Program (B J H : Type*) where
  /-- The vector to be synthesized. -/
  target : H
  /-- The column at each index. -/
  column : J → H
  /-- The input position and required bit, when the column is conditional. -/
  label : J → Option (B × Bool)

namespace Program

variable {B J H : Type*}

/-- Free columns are always available. Conditional columns require the indicated input bit. -/
def Available (P : Program B J H) (x : B → Bool) (j : J) : Prop :=
  match P.label j with
  | none => True
  | some (b, v) => x b = v

/-- Availability is decidable by inspecting the column label and at most one input bit. -/
instance (P : Program B J H) (x : B → Bool) (j : J) : Decidable (P.Available x j) := by
  unfold Available
  split <;> infer_instance

variable [Fintype J]

/-- All column indices enabled by the input, retaining indices carrying the same label. -/
def availableColumns (P : Program B J H) (x : B → Bool) : Finset J :=
  Finset.univ.filter (P.Available x)

/-- Membership in the available index set is exactly the input-label test. -/
theorem mem_available_columns (P : Program B J H) (x : B → Bool) (j : J) :
    j ∈ P.availableColumns x ↔ P.Available x j := by
  simp [availableColumns]

variable {𝕜 : Type*} [RCLike 𝕜] [AddCommGroup H] [Module 𝕜 H]

/-- The column synthesis map from the full coefficient space. -/
def synthesis (P : Program B J H) : (J → 𝕜) →ₗ[𝕜] H where
  toFun c := ∑ j, c j • P.column j
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    change (∑ j, (a * c j) • P.column j) = a • ∑ j, c j • P.column j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _

/-- Restrict coefficients to the unavailable column indices. -/
def unavailableCoefficients (P : Program B J H) (x : B → Bool) :
    (J → 𝕜) →ₗ[𝕜] ({j // ¬ P.Available x j} → 𝕜) where
  toFun c j := c j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The subspace synthesized by coefficients supported on available column indices. -/
def availableSpan (P : Program B J H) (x : B → Bool) : Submodule 𝕜 H :=
  (P.unavailableCoefficients (𝕜 := 𝕜) x).ker.map P.synthesis

/-- Each available column belongs to the synthesis subspace, via a unit coefficient. -/
theorem column_mem_available_span (P : Program B J H) {x : B → Bool} {j : J}
    (hj : P.Available x j) : P.column j ∈ P.availableSpan (𝕜 := 𝕜) x := by
  classical
  refine ⟨Pi.single (M := fun _ => 𝕜) j 1, LinearMap.mem_ker.mpr (funext fun i => ?_), ?_⟩
  · have hne : (i : J) ≠ j := fun h => i.property (h.symm ▸ hj)
    change Pi.single (M := fun _ => 𝕜) j 1 i = 0
    exact Pi.single_eq_of_ne (M := fun _ => 𝕜) hne 1
  · change (∑ k, Pi.single (M := fun _ => 𝕜) j 1 k • P.column k) = P.column j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [Pi.single_eq_of_ne (M := fun _ => 𝕜) hk, zero_smul]
    · simp

/-- The synthesis subspace agrees with the span of the available vectors. The cost
still uses the original indexed family, so equal vectors retain separate coordinates. -/
theorem available_span_eq_span (P : Program B J H) (x : B → Bool) :
    P.availableSpan (𝕜 := 𝕜) x = Submodule.span 𝕜 (P.column '' {j | P.Available x j}) := by
  apply le_antisymm
  · rintro _ ⟨c, hc, rfl⟩
    change (∑ j, c j • P.column j) ∈ Submodule.span 𝕜 _
    apply Submodule.sum_mem
    intro j _
    by_cases hj : P.Available x j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · have hz : c j = 0 := congrFun (LinearMap.mem_ker.mp hc) ⟨j, hj⟩
      simp [hz]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact P.column_mem_available_span hj

/-- A positive witness synthesizes the target and is zero at every unavailable index. -/
def PositiveWitness (P : Program B J H) (x : B → Bool) (c : J → 𝕜) : Prop :=
  P.synthesis c = P.target ∧ ∀ j, ¬ P.Available x j → c j = 0

/-- A negative witness normalizes the target and annihilates all available columns. -/
def NegativeWitness (P : Program B J H) (x : B → Bool) (ω : H →ₗ[𝕜] 𝕜) : Prop :=
  ω P.target = 1 ∧ ∀ j, P.Available x j → ω (P.column j) = 0

/-- Acceptance means that the target belongs to the available span. -/
def Accepts (P : Program B J H) (x : B → Bool) : Prop :=
  P.target ∈ P.availableSpan (𝕜 := 𝕜) x

/-- The target belongs to the available span exactly when a supported coefficient witness exists. -/
theorem accepts_iff_exists_positive_witness (P : Program B J H) (x : B → Bool) :
    P.Accepts (𝕜 := 𝕜) x ↔ ∃ c : J → 𝕜, P.PositiveWitness x c := by
  change (∃ c, c ∈ (P.unavailableCoefficients (𝕜 := 𝕜) x).ker ∧
    P.synthesis c = P.target) ↔ _
  constructor
  · rintro ⟨c, hc, ht⟩
    exact ⟨c, ht, fun j hj => congrFun (LinearMap.mem_ker.mp hc) ⟨j, hj⟩⟩
  · rintro ⟨c, ht, hc⟩
    exact ⟨c, LinearMap.mem_ker.mpr (funext fun j => hc j j.property), ht⟩

/-- Applying a linear functional to synthesis pairs all coefficient and column-action
coordinates, including coordinates indexed by repeated columns. -/
theorem apply_synthesis (P : Program B J H) (ω : H →ₗ[𝕜] 𝕜) (c : J → 𝕜) :
    ω (P.synthesis c) = ∑ j, c j * ω (P.column j) := by
  simp [synthesis, map_sum, smul_eq_mul]

/-- A negative witness certifies rejection. -/
theorem not_accepts_of_negative_witness {P : Program B J H} {x : B → Bool}
    {ω : H →ₗ[𝕜] 𝕜} (hω : P.NegativeWitness x ω) : ¬ P.Accepts (𝕜 := 𝕜) x := by
  intro hx
  obtain ⟨c, hc⟩ := (P.accepts_iff_exists_positive_witness x).mp hx
  have hzero (j : J) : c j * ω (P.column j) = 0 := by
    by_cases hj : P.Available x j
    · simp [hω.2 j hj]
    · simp [hc.2 j hj]
  have h := P.apply_synthesis ω c
  rw [hc.1, hω.1] at h
  exact one_ne_zero (by simpa only [hzero, Finset.sum_const_zero] using h)

/-- Every rejected input has a negative witness, obtained by separating the target in
the quotient by the available span. -/
theorem exists_negative_witness_of_not_accepts {P : Program B J H} {x : B → Bool}
    (hx : ¬ P.Accepts (𝕜 := 𝕜) x) : ∃ ω : H →ₗ[𝕜] 𝕜, P.NegativeWitness x ω := by
  classical
  let K := P.availableSpan (𝕜 := 𝕜) x
  have ht : K.mkQ P.target ≠ 0 := by
    intro h
    apply hx
    change P.target ∈ K
    rw [← K.ker_mkQ]
    exact LinearMap.mem_ker.mpr h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one 𝕜 ht
  refine ⟨f.comp K.mkQ, hf, fun j hj => ?_⟩
  have hcol : P.column j ∈ K := P.column_mem_available_span hj
  change f (K.mkQ (P.column j)) = 0
  rw [← K.ker_mkQ] at hcol
  rw [LinearMap.mem_ker.mp hcol, map_zero]

/-- The squared Euclidean norm of the vector of positive coefficients. -/
noncomputable def positiveCost (c : J → 𝕜) : ℝ :=
  ‖(WithLp.toLp 2 c : EuclideanSpace 𝕜 J)‖ ^ 2

/-- The squared Euclidean norm of the functional's evaluations on all columns.
The evaluations on unavailable columns are included. -/
noncomputable def negativeCost (P : Program B J H) (ω : H →ₗ[𝕜] 𝕜) : ℝ :=
  positiveCost (fun j => ω (P.column j))

/-- The positive cost expands into a sum of squared coordinate moduli. -/
theorem positive_cost_eq_sum (c : J → 𝕜) : positiveCost c = ∑ j, ‖c j‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

/-- The negative cost sums squared moduli over the full indexed column family. -/
theorem negative_cost_eq_sum (P : Program B J H) (ω : H →ₗ[𝕜] 𝕜) :
    P.negativeCost ω = ∑ j, ‖ω (P.column j)‖ ^ 2 :=
  positive_cost_eq_sum _

/-- Any positive and negative witnesses for the same program on opposite inputs have
cost product at least one, by normalization and finite Cauchy–Schwarz. -/
theorem one_le_cost_product {P : Program B J H} {x y : B → Bool}
    {c : J → 𝕜} {ω : H →ₗ[𝕜] 𝕜}
    (hc : P.PositiveWitness x c) (hω : P.NegativeWitness y ω) :
    1 ≤ positiveCost c * P.negativeCost ω := by
  have hpair : (∑ j, c j * ω (P.column j)) = 1 := by
    rw [← P.apply_synthesis ω c, hc.1, hω.1]
  have hnorm : 1 ≤ ∑ j, ‖c j‖ * ‖ω (P.column j)‖ := by
    simpa only [hpair, norm_one, norm_mul] using
      (norm_sum_le Finset.univ (fun j => c j * ω (P.column j)))
  have hsq := (sq_le_sq₀ (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one.trans hnorm)).mpr hnorm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ‖c j‖) (fun j => ‖ω (P.column j)‖)
  rw [positive_cost_eq_sum, negative_cost_eq_sum]
  simpa only [one_pow] using hsq.trans hcs

/-- Rescale the target while retaining the column family and its labels. -/
def scaleTarget (P : Program B J H) (a : 𝕜) : Program B J H :=
  { P with target := a • P.target }

/-- Rescaling the target rescales a positive witness and multiplies its cost by
the squared modulus of the scale. -/
theorem positive_witness_scale_target {P : Program B J H} {x : B → Bool}
    {c : J → 𝕜} (hc : P.PositiveWitness x c) (a : 𝕜) :
    (P.scaleTarget a).PositiveWitness x (a • c) ∧
      positiveCost (a • c) = ‖a‖ ^ 2 * positiveCost c := by
  refine ⟨⟨?_, fun j hj => ?_⟩, ?_⟩
  · change P.synthesis (a • c) = a • P.target
    rw [map_smul, hc.1]
  · change a * c j = 0
    rw [hc.2 j hj, mul_zero]
  · simp only [positive_cost_eq_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      Finset.mul_sum]

/-- A nonzero target scaling transports a negative witness by the inverse scale,
dividing its full column-action cost by the squared modulus of the scale. -/
theorem negative_witness_scale_target {P : Program B J H} {x : B → Bool}
    {ω : H →ₗ[𝕜] 𝕜} (hω : P.NegativeWitness x ω) {a : 𝕜} (ha : a ≠ 0) :
    (P.scaleTarget a).NegativeWitness x (a⁻¹ • ω) ∧
      (P.scaleTarget a).negativeCost (a⁻¹ • ω) = P.negativeCost ω / ‖a‖ ^ 2 := by
  refine ⟨⟨?_, fun j hj => ?_⟩, ?_⟩
  · change a⁻¹ * ω (a • P.target) = 1
    rw [map_smul, hω.1, smul_eq_mul, mul_one, inv_mul_cancel₀ ha]
  · change a⁻¹ * ω (P.column j) = 0
    rw [hω.2 j hj, mul_zero]
  · simp only [negative_cost_eq_sum, scaleTarget, LinearMap.smul_apply, smul_eq_mul,
      norm_mul, mul_pow, norm_inv, inv_pow, ← Finset.mul_sum]
    rw [div_eq_mul_inv, mul_comm]

end Program
end Qatlib.Concepts.SpanPrograms
