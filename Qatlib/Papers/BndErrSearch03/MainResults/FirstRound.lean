/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.VerifierAccuracy
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.PrepareUnitary

@[expose] public section

/-!
# The first checker call in superposition

The uniform selection in [HoyerMoscaDeWolf2003, pp. 4–5] uses an
arbitrary finite nonempty address set. Its flag probability is the
average of all checker probabilities, including the factor 1/n.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

open Qatlib.Concepts.BlockEncoding.EncodingCore Finset

variable [Fintype I] [DecidableEq I]

/-- Number of indices whose true bit is set. -/
def count (f : I → Bool) : ℕ := (univ.filter fun i => f i).card

/-- Density of marked addresses. -/
def fraction (f : I → Bool) : ℝ := count f / (Fintype.card I : ℝ)

omit [DecidableEq I] in
/-- The count of marked indices is a sum of indicators. -/
theorem count_eq (f : I → Bool) : (count f : ℝ) = ∑ i, if f i then (1 : ℝ) else 0 := by
  simp [count]

omit [DecidableEq I] in
/-- The number of marked addresses does not exceed the search space. -/
theorem count_le (f : I → Bool) : count f ≤ Fintype.card I := card_le_univ _

/-- A fixed seed and a single unitary reflection prepare equal address amplitudes. -/
def spread (i₀ : I) : Gate I :=
  nonnegativePrepare (fun _ : I => (Real.sqrt (Fintype.card I))⁻¹) i₀

/-- The address preparation is unitary for every choice of the seed. -/
theorem spread_unitary (i₀ : I) : spread i₀ ∈ unitaryGroup I ℂ := by
  have : Nonempty I := ⟨i₀⟩
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  apply nonnegativePrepare_unitary _ _ (fun _ => by positivity)
  simp [inv_pow, Real.sq_sqrt hn.le, hn.ne']

omit [Fintype I] in
/-- The selected column of the preparation has equal entries. -/
theorem spread_column_aux (i₀ : I) (n : ℕ) (i : I) :
    nonnegativePrepare (fun _ : I => (Real.sqrt n)⁻¹) i₀ i i₀ =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) :=
  nonnegativePrepare_column _ _ (fun _ => by positivity) _

/-- Each address gets exactly the inverse of the cardinality as its Born mass. -/
theorem spread_mass (i₀ i : I) : ‖spread i₀ i i₀‖ ^ 2 = (Fintype.card I : ℝ)⁻¹ := by
  rw [spread, spread_column_aux, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity)]

variable (V : Verifier X I W)

/-- The paper's A₁. Prepare the address, then make one indexed checker call. -/
def firstRound (i₀ : I) : Experiment V (I × Bool) where
  Record := I × W
  seed := (i₀,V.blank)
  run := fun x => controlledBlock (V.gate x) * TensorGate (spread i₀) (1 : Gate W)
  read := fun r => (r.1, V.answer r.2)
  calls := 1
  circuit := (Uses.lookup (V := V) (fun i => i)).mul
    ((Uses.free _ (spread_unitary i₀)).tensor (.free _ (unitaryGroup W ℂ).one_mem))

/-- The actual checker output is retained as workspace, with equal address amplitudes. -/
theorem first_state (i₀ : I) (x : X) (i : I) (w : W) :
    (firstRound V i₀).state x (i,w) = spread i₀ i i₀ * V.column x i w :=
  fresh_entry (V.gate x) (spread i₀) i i₀ w V.blank

/-- The positive flag mass on any set of addresses is the sum of the
corresponding single-check probabilities divided by the search space size. -/
theorem first_joint (i₀ : I) (x : X) (g : I → Bool) :
    (firstRound V i₀).prob x (fun z => g z.1 && z.2) =
      (∑ i, if g i then V.yes x i else 0) / (Fintype.card I : ℝ) := by
  change (∑ z : I × W, if g z.1 && V.answer z.2 then
      ‖(firstRound V i₀).state x z‖ ^ 2 else 0) = _
  rw [Fintype.sum_prod_type, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g i
  · rw [ite_eq_left h, Verifier.yes, mass, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [first_state, norm_mul, mul_pow, spread_mass]
    simp [h, mul_ite]
  simp [h]

/-- The total flag probability is the average of all single-check probabilities. -/
theorem first_average (i₀ : I) (x : X) :
    (firstRound V i₀).prob x Prod.snd =
      (∑ i, V.yes x i) / (Fintype.card I : ℝ) := by
  simpa using first_joint V i₀ x (fun _ => true)

end Qatlib.Papers.BndErrSearch03.MainResults.Search
