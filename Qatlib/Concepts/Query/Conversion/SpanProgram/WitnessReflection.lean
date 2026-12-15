/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.Pseudoinverse
public import Qatlib.Concepts.Search.Walks.WalkSearch.Spectral.CompleteCSDecomposition
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
import Lean.Elab.Tactic.NormCast

@[expose] public section

/-!
# Port-labeled span programs and witness reflections

A column port is free or labeled by an input coordinate and its required bit.
A positive witness combines available columns to reach the target. A negative
witness annihilates all available columns and pairs to one with the target.
Witness sizes are the infima of the corresponding squared costs on feasible inputs.

The walk adds a target port to the column map and reflects about its kernel and
the available-port subspace. A lifted positive witness is a fixed vector of
this walk. A negative witness excludes target amplitude on the common fixed space
of these projectors. The two projectors give cosine-sine coordinates for the walk.
-/

namespace Qatlib.Concepts.SpanProgram.WitnessReflection

open Matrix
open scoped BigOperators
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)
open Qatlib.Foundations.PureStateMath.Reflection
  (ReflectionAbout reflectionAbout_unitary applyGate_reflectionAbout_of_fixed)
open Qatlib.Concepts.CoherentSim.CoherentOAA
  (matrixPseudoinverse matrixPseudoinverse_projectors mul_matrixPseudoinverse_mul)
open Qatlib.Concepts.WalkSearch.Spectral
  (CSIndex csCanonicalP csCanonicalQ complete_two_projector_cs_normal_form)

variable {Row Port Input : Type*}

/-- A finite column map with a target and one input label per port, or no label for a free port. -/
structure PortProgram (Row Port Input : Type*) where
  columns : Matrix Row Port ℝ
  target : Row → ℝ
  label : Port → Option (Input × Bool)

/-- A free port is available on every input, and a labeled port requires its specified bit. -/
def PortProgram.available (p : PortProgram Row Port Input) (x : Input → Bool) (j : Port) : Bool :=
  match p.label j with
  | none => true
  | some (i, bit) => x i == bit

/-- A positive witness realizes the target with coefficients supported on the available ports. -/
def PositiveWitness [Fintype Port] (p : PortProgram Row Port Input)
    (x : Input → Bool) (w : Port → ℝ) : Prop :=
  p.columns.mulVec w = p.target ∧ ∀ j, p.available x j = false → w j = 0

/-- A negative witness has unit pairing with the target and vanishes on available columns. -/
def NegativeWitness [Fintype Row] (p : PortProgram Row Port Input)
    (x : Input → Bool) (h : Row → ℝ) : Prop :=
  h ⬝ᵥ p.target = 1 ∧ ∀ j, p.available x j = true → (h ᵥ* p.columns) j = 0

/-- The coefficient-squared cost of a positive witness. -/
noncomputable def positiveCost [Fintype Port] (w : Port → ℝ) : ℝ :=
  ∑ j, w j ^ 2

/-- The squared norm of the negative witness evaluated on all columns. -/
noncomputable def negativeCost [Fintype Row] [Fintype Port]
    (p : PortProgram Row Port Input) (h : Row → ℝ) : ℝ :=
  positiveCost (h ᵥ* p.columns)

/-- The infimal coefficient cost over feasible positive witnesses. -/
noncomputable def positiveWitnessSize [Fintype Port] (p : PortProgram Row Port Input)
    (x : Input → Bool) : ℝ :=
  sInf {r | ∃ w, PositiveWitness p x w ∧ positiveCost w = r}

/-- The infimal dual cost over feasible negative witnesses. -/
noncomputable def negativeWitnessSize [Fintype Row] [Fintype Port] (p : PortProgram Row Port Input)
    (x : Input → Bool) : ℝ :=
  sInf {r | ∃ h, NegativeWitness p x h ∧ negativeCost p h = r}

/-- An attained lower bound is the infimum of the feasible costs. -/
private theorem infimum_at_minimum {W : Type*} {feasible : W → Prop} {cost : W → ℝ} {w : W}
    (hw : feasible w) (hmin : ∀ v, feasible v → cost w ≤ cost v) :
    sInf {r | ∃ v, feasible v ∧ cost v = r} = cost w := by
  have hmem : cost w ∈ {r | ∃ v, feasible v ∧ cost v = r} := ⟨w, hw, rfl⟩
  have hlo : ∀ r ∈ {r | ∃ v, feasible v ∧ cost v = r}, cost w ≤ r := by
    rintro _ ⟨v, hv, rfl⟩
    exact hmin v hv
  exact le_antisymm (csInf_le ⟨cost w, hlo⟩ hmem) (le_csInf ⟨cost w, hmem⟩ hlo)

/-- A minimizing positive witness certifies its witness size. -/
theorem positive_witness_size_eq [Fintype Port] {p : PortProgram Row Port Input}
    {x : Input → Bool} {w : Port → ℝ} (hw : PositiveWitness p x w)
    (hmin : ∀ u, PositiveWitness p x u → positiveCost w ≤ positiveCost u) :
    positiveWitnessSize p x = positiveCost w :=
  infimum_at_minimum hw hmin

/-- A minimizing negative witness certifies its witness size. -/
theorem negative_witness_size_eq [Fintype Row] [Fintype Port] {p : PortProgram Row Port Input}
    {x : Input → Bool} {h : Row → ℝ} (hh : NegativeWitness p x h)
    (hmin : ∀ g, NegativeWitness p x g → negativeCost p h ≤ negativeCost p g) :
    negativeWitnessSize p x = negativeCost p h :=
  infimum_at_minimum hh hmin

/-- A functional annihilating the available columns has zero pairing with every supported
linear combination of those columns. -/
theorem witness_pairing_eq_zero [Fintype Row] [Fintype Port] (p : PortProgram Row Port Input)
    (x : Input → Bool) (w : Port → ℝ) (h : Row → ℝ)
    (hw : ∀ j, p.available x j = false → w j = 0)
    (hh : ∀ j, p.available x j = true → (h ᵥ* p.columns) j = 0) :
    h ⬝ᵥ p.columns.mulVec w = 0 := by
  rw [Matrix.dotProduct_mulVec]
  apply Finset.sum_eq_zero
  intro j _
  cases hj : p.available x j
  · rw [hw j hj, mul_zero]
  · rw [hh j hj, zero_mul]

/-- A normalized negative witness excludes every feasible positive witness on the same input. -/
theorem witnesses_incompatible [Fintype Row] [Fintype Port] {p : PortProgram Row Port Input}
    {x : Input → Bool} {w : Port → ℝ} {h : Row → ℝ}
    (hw : PositiveWitness p x w) (hh : NegativeWitness p x h) : False := by
  have hp := witness_pairing_eq_zero p x w h hw.2 hh.2
  rw [hw.1, hh.1] at hp
  exact one_ne_zero hp

/-- Add a port containing the negated target, indexed by `none`. -/
noncomputable def augmentedMap (p : PortProgram Row Port Input) : Matrix Row (Option Port) ℂ :=
  Matrix.of fun i j =>
    match j with
    | none => -(p.target i : ℂ)
    | some j => (p.columns i j : ℂ)

/-- Lift a coefficient vector with unit amplitude on the target port. -/
noncomputable def liftedWitness (w : Port → ℝ) : Option Port → ℂ
  | none => 1
  | some j => (w j : ℂ)

/-- A positive witness lifts to a vector in the kernel of the augmented map. -/
theorem augmented_map_lifted_witness [Fintype Port] {p : PortProgram Row Port Input}
    {x : Input → Bool} {w : Port → ℝ} (h : PositiveWitness p x w) :
    (augmentedMap p).mulVec (liftedWitness w) = 0 := by
  funext i
  have hr : (∑ j, p.columns i j * w j) = p.target i := congrFun h.1 i
  have hc : (∑ j, (p.columns i j : ℂ) * (w j : ℂ)) = (p.target i : ℂ) := by
    exact_mod_cast hr
  change (∑ j : Option Port, augmentedMap p i j * liftedWitness w j) = 0
  rw [Fintype.sum_option]
  simp only [augmentedMap, Matrix.of_apply, liftedWitness, mul_one, hc, neg_add_cancel]

/-- The projector onto the nullspace of a rectangular matrix. -/
noncomputable def kernelProjector {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (A : Matrix R C ℂ) : Matrix C C ℂ :=
  1 - matrixPseudoinverse A * A

/-- The pseudoinverse construction gives an orthogonal projector. -/
theorem kernel_projector_orthogonal {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (A : Matrix R C ℂ) :
    IsOrthogonalProjector (kernelProjector A) :=
  (matrixPseudoinverse_projectors A).2.one_sub

/-- The fixed space of the kernel projector is exactly the nullspace. -/
theorem kernel_projector_fixed_iff {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (A : Matrix R C ℂ) (z : C → ℂ) :
    (kernelProjector A).mulVec z = z ↔ A.mulVec z = 0 := by
  rw [kernelProjector, Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · intro hz
    have hp : (matrixPseudoinverse A * A).mulVec z = 0 := sub_eq_self.mp hz
    have ha : A * (matrixPseudoinverse A * A) = A := by
      simpa only [← Matrix.mul_assoc] using mul_matrixPseudoinverse_mul A
    calc
      A.mulVec z = (A * (matrixPseudoinverse A * A)).mulVec z := by rw [ha]
      _ = A.mulVec ((matrixPseudoinverse A * A).mulVec z) :=
        (Matrix.mulVec_mulVec ..).symm
      _ = 0 := by rw [hp, Matrix.mulVec_zero]
  · intro hz
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, sub_zero]

/-- The target port is always available and the remaining ports follow their input labels. -/
def targetAvailable (p : PortProgram Row Port Input) (x : Input → Bool) : Option Port → Bool
  | none => true
  | some j => p.available x j

/-- The diagonal projector onto the target and all available labeled ports. -/
noncomputable def availableProjector [DecidableEq Port]
    (p : PortProgram Row Port Input) (x : Input → Bool) : Matrix (Option Port) (Option Port) ℂ :=
  Matrix.diagonal fun j => if targetAvailable p x j then 1 else 0

/-- The available-port operator is orthogonal and idempotent. -/
theorem available_projector_orthogonal [Fintype Port] [DecidableEq Port]
    (p : PortProgram Row Port Input) (x : Input → Bool) :
    IsOrthogonalProjector (availableProjector p x) := by
  constructor
  · change availableProjector p x * availableProjector p x = _
    simp only [availableProjector, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext j
    cases targetAvailable p x j <;> simp
  · change (availableProjector p x)ᴴ = _
    simp only [availableProjector, Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext j
    cases hj : targetAvailable p x j <;> simp [hj]

/-- The available-port projection fixes a lifted positive witness. -/
theorem available_projector_fixes_witness [Fintype Port] [DecidableEq Port]
    {p : PortProgram Row Port Input} {x : Input → Bool} {w : Port → ℝ}
    (h : PositiveWitness p x w) : (availableProjector p x).mulVec (liftedWitness w) = liftedWitness w := by
  funext j
  rw [availableProjector, Matrix.mulVec_diagonal]
  cases j with
  | none => simp [targetAvailable, liftedWitness]
  | some j =>
    cases hj : p.available x j
    · simp [targetAvailable, liftedWitness, hj, h.2 j hj]
    · simp [targetAvailable, liftedWitness, hj]

variable [Fintype Row] [Fintype Port] [DecidableEq Row] [DecidableEq Port]

/-- A negative witness makes the target amplitude zero on the intersection of the kernel
and the available-port subspace. -/
theorem negative_witness_kernel_target_zero {p : PortProgram Row Port Input}
    {x : Input → Bool} {h : Row → ℝ} (hh : NegativeWitness p x h) (z : Option Port → ℂ)
    (hk : (kernelProjector (augmentedMap p)).mulVec z = z)
    (ha : (availableProjector p x).mulVec z = z) : z none = 0 := by
  have hAz := (kernel_projector_fixed_iff (augmentedMap p) z).mp hk
  let dual : Row → ℂ := fun i => (h i : ℂ)
  have hzero : dual ⬝ᵥ (augmentedMap p).mulVec z = 0 := by
    rw [hAz]
    simp
  rw [Matrix.dotProduct_mulVec] at hzero
  unfold dotProduct at hzero
  rw [Fintype.sum_option] at hzero
  have htarget : (dual ᵥ* augmentedMap p) none = -1 := by
    have ht : (∑ i, (h i : ℂ) * (p.target i : ℂ)) = 1 := by
      have htReal : (∑ i, h i * p.target i) = 1 := hh.1
      exact_mod_cast htReal
    change (∑ i, (h i : ℂ) * -(p.target i : ℂ)) = -1
    simp only [mul_neg, Finset.sum_neg_distrib, ht]
  have hport : ∀ j : Port, (dual ᵥ* augmentedMap p) (some j) * z (some j) = 0 := by
    intro j
    cases hj : p.available x j
    · have hz := congrFun ha (some j)
      rw [availableProjector, Matrix.mulVec_diagonal] at hz
      have hz0 : z (some j) = 0 := by simpa [targetAvailable, hj] using hz.symm
      rw [hz0, mul_zero]
    · have hu : (∑ i, h i * p.columns i j) = 0 := hh.2 j hj
      have huC : (∑ i, (h i : ℂ) * (p.columns i j : ℂ)) = 0 := by
        exact_mod_cast hu
      change (∑ i, (h i : ℂ) * (p.columns i j : ℂ)) * z (some j) = 0
      rw [huC, zero_mul]
  rw [htarget, Finset.sum_eq_zero (fun j _ => hport j), add_zero, neg_one_mul] at hzero
  exact neg_eq_zero.mp hzero

/-- First reflect about the augmented kernel, then about the available-port subspace. -/
noncomputable def reflectionWalk (p : PortProgram Row Port Input) (x : Input → Bool) :
    Matrix (Option Port) (Option Port) ℂ :=
  ReflectionAbout (availableProjector p x) * ReflectionAbout (kernelProjector (augmentedMap p))

/-- The product walk is unitary for every input and column map. -/
theorem reflection_walk_unitary (p : PortProgram Row Port Input) (x : Input → Bool) :
    reflectionWalk p x ∈ Matrix.unitaryGroup (Option Port) ℂ :=
  (Matrix.unitaryGroup (Option Port) ℂ).mul_mem
    (reflectionAbout_unitary (available_projector_orthogonal p x))
    (reflectionAbout_unitary (kernel_projector_orthogonal (augmentedMap p)))

/-- The lifted positive witness is a zero-phase vector with target coordinate one. -/
theorem positive_witness_walk_fixed {p : PortProgram Row Port Input} {x : Input → Bool}
    {w : Port → ℝ} (h : PositiveWitness p x w) :
    (reflectionWalk p x).mulVec (liftedWitness w) = liftedWitness w := by
  have hk := (kernel_projector_fixed_iff (augmentedMap p) (liftedWitness w)).mpr
    (augmented_map_lifted_witness h)
  rw [reflectionWalk, ← Matrix.mulVec_mulVec]
  rw [show (ReflectionAbout (kernelProjector (augmentedMap p))).mulVec (liftedWitness w) =
    liftedWitness w from applyGate_reflectionAbout_of_fixed hk]
  exact applyGate_reflectionAbout_of_fixed (available_projector_fixes_witness h)

/-- A surjective isometry transports the reflection about a conjugated projector. -/
private theorem reflection_conjugate {H J : Type*} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] (V : Matrix H J ℂ) (P : Matrix J J ℂ)
    (hV : V * Vᴴ = 1) : ReflectionAbout (V * P * Vᴴ) = V * ReflectionAbout P * Vᴴ := by
  simp only [ReflectionAbout, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hV]

/-- A complete cosine-sine frame conjugates the span-program walk to the product of the
endpoint and two-dimensional interior block reflections. -/
theorem reflection_walk_cs_normal_form {R : Type*} {J : Type} {D : Type*}
    [Fintype R] [Fintype J] [DecidableEq R] [DecidableEq J]
    (p : PortProgram R J D) (x : D → Bool) :
    ∃ (a b c d m : ℕ) (t : Fin m → ℝ) (V : Matrix (Option J) (CSIndex a b c d m) ℂ),
      letI : DecidableEq (CSIndex a b c d m) := inferInstance
      (∀ i, 0 < t i ∧ t i < 1) ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        reflectionWalk p x = V *
          (ReflectionAbout (csCanonicalP a b c d m) * ReflectionAbout (csCanonicalQ a b c d m t)) *
          Vᴴ := by
  obtain ⟨a, b, c, d, m, t, V, ht, hV, hVV, hp, hq⟩ :=
    complete_two_projector_cs_normal_form (Option J) (availableProjector p x)
      (kernelProjector (augmentedMap p)) (available_projector_orthogonal p x)
      (kernel_projector_orthogonal (augmentedMap p))
  let _ : DecidableEq (CSIndex a b c d m) := inferInstance
  have hIso : Vᴴ * V = 1 := hV
  refine ⟨a, b, c, d, m, t, V, ht, hIso, hVV, ?_⟩
  unfold reflectionWalk
  rw [hp, hq, reflection_conjugate V _ hVV, reflection_conjugate V _ hVV]
  let P := ReflectionAbout (csCanonicalP a b c d m)
  let Q := ReflectionAbout (csCanonicalQ a b c d m t)
  change (V * P * Vᴴ) * (V * Q * Vᴴ) = V * (P * Q) * Vᴴ
  calc
    _ = (V * P) * (Vᴴ * V) * Q * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hIso, Matrix.mul_one, Matrix.mul_assoc]

end Qatlib.Concepts.SpanProgram.WitnessReflection
