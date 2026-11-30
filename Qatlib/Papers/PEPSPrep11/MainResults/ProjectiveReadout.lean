/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PEPSPrep11.MainResults.PerVertex
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Born probabilities for alternating PEPS ground-space measurements

[Schwarz, Temme and Verstraete, Lemma 3](https://arxiv.org/abs/1104.1410v2)
uses two rank-one ground projectors and their complements. This module
computes the two possible rejected branches of a round as unnormalized
vectors. Summing their squared norms yields the exact failure law of
Eq. (15), including the zero-overlap and unit-overlap cases.

The projected ground vectors are supplied. The result charges one
initial projection and at most two projections per retry. Spectral
filter implementation and the construction of the PEPS parent
Hamiltonians are separate.
-/

set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace BigOperators
open InnerProductSpace
open Qatlib.Papers.PEPSPrep11.MainResults
open Qatlib.Papers.PEPSPrep11.MainResults.AlternatingMeasurement
open Qatlib.Papers.PEPSPrep11.MainResults.PreparationRuntime

namespace Qatlib.Papers.PEPSPrep11.MainResults.ProjectiveReadout

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The rejection branch of a rank-one ground-state measurement.
For a unit vector this is the orthogonal complement of the ground projector. -/
def reject (ground : E) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E - rankOne ℂ ground ground

/-- The squared overlap of the old state with the target ground vector. -/
def overlap (old target : E) : ℝ := ‖⟪target, old⟫_ℂ‖ ^ 2

/-- The rejected state has no component along a normalized ground vector. -/
theorem inner_reject (ground x : E) (hg : ‖ground‖ = 1) :
    ⟪ground, reject ground x⟫_ℂ = 0 := by
  simp [reject, inner_sub_right, inner_smul_right, hg]

/-- The two projected branches partition the input squared norm. -/
theorem measurement_mass_split (ground x : E) (hg : ‖ground‖ = 1) :
    ‖rankOne ℂ ground ground x‖ ^ 2 + ‖reject ground x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : ⟪rankOne ℂ ground ground x, reject ground x⟫_ℂ = 0 := by
    simp [inner_smul_left, inner_reject ground x hg]
  have hsum : rankOne ℂ ground ground x + reject ground x = x := by
    simp [reject]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at h
  simpa only [pow_two] using h.symm

/-- Initial rejection has Born probability one minus the squared overlap. -/
theorem initial_reject_mass (old target : E) (ho : ‖old‖ = 1) (ht : ‖target‖ = 1) :
    ‖reject target old‖ ^ 2 = 1 - overlap old target := by
  have h := measurement_mass_split target old ht
  simp [norm_smul, ho, ht, overlap] at h ⊢
  linarith

/-- Each rejected round returns to the initial rejected ray. Its two
unnormalized branches have scalar factors `1 - p` and `p`. -/
theorem rejected_round_branches (old target : E) (ho : ‖old‖ = 1) (ht : ‖target‖ = 1) :
    let x := reject target old
    let p := overlap old target
    reject target (rankOne ℂ old old x) = ((1 - p : ℝ) : ℂ) • x ∧
      reject target (reject old x) = (p : ℂ) • x := by
  dsimp only
  have hself : ⟪old, old⟫_ℂ = 1 := by simp [ho]
  have hproduct : ⟪target, old⟫_ℂ * ⟪old, target⟫_ℂ = (overlap old target : ℂ) := by
    rw [← inner_conj_symm old target, mul_comm]
    simpa only [overlap, Complex.normSq_eq_norm_sq] using
      (Complex.normSq_eq_conj_mul_self (z := ⟪target, old⟫_ℂ)).symm
  have hcoeff : ⟪old, reject target old⟫_ℂ = ((1 - overlap old target : ℝ) : ℂ) := by
    simp only [reject, sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_right, rankOne_apply, inner_smul_right, hself, hproduct, Complex.ofReal_sub,
      Complex.ofReal_one]
  have hfirst : reject target (rankOne ℂ old old (reject target old)) =
      ((1 - overlap old target : ℝ) : ℂ) • reject target old := by
    rw [rankOne_apply, hcoeff, map_smul]
  have hid : reject target (reject target old) = reject target old := by
    change reject target old - rankOne ℂ target target (reject target old) = reject target old
    simp [inner_reject target old ht]
  refine ⟨hfirst, ?_⟩
  have hsecond : reject old (reject target old) =
      reject target old - rankOne ℂ old old (reject target old) := rfl
  rw [hsecond, map_sub, hid, hfirst]
  calc
    _ = (1 : ℂ) • reject target old -
        ((1 - overlap old target : ℝ) : ℂ) • reject target old := by rw [one_smul]
    _ = _ := by
      rw [← sub_smul]
      simp [Complex.ofReal_sub]

/-- Sum of Born weights of all histories which reject in every remaining round.
A round measures the old projector, then the new projector, and only the
rejected branches of the new projector continue. -/
def failureFrom (old target : E) : ℕ → E → ℝ
  | 0, x => ‖x‖ ^ 2
  | m + 1, x =>
      failureFrom old target m (reject target (rankOne ℂ old old x)) +
        failureFrom old target m (reject target (reject old x))

/-- Sum of Born weights of histories that reach the target within the
remaining rounds. The accepted branch stops at its first target projection. -/
def successFrom (old target : E) : ℕ → E → ℝ
  | 0, _ => 0
  | m + 1, x =>
      let accepted := rankOne ℂ old old x
      let rejected := reject old x
      ‖rankOne ℂ target target accepted‖ ^ 2 + ‖rankOne ℂ target target rejected‖ ^ 2 +
        successFrom old target m (reject target accepted) +
        successFrom old target m (reject target rejected)

/-- The stopped and still-rejected history weights exhaust the input Born mass. -/
theorem success_add_failure (old target : E) (ho : ‖old‖ = 1) (ht : ‖target‖ = 1)
    (m : ℕ) (x : E) :
    successFrom old target m x + failureFrom old target m x = ‖x‖ ^ 2 := by
  induction m generalizing x with
  | zero => simp [successFrom, failureFrom]
  | succ m ih =>
      simp only [successFrom, failureFrom]
      linarith [ih (reject target (rankOne ℂ old old x)), ih (reject target (reject old x)),
        measurement_mass_split old x ho,
        measurement_mass_split target (rankOne ℂ old old x) ht,
        measurement_mass_split target (reject old x) ht]

/-- Branch weights scale quadratically in a complex amplitude. -/
theorem failure_from_smul (old target : E) (m : ℕ) (c : ℂ) (x : E) :
    failureFrom old target m (c • x) = ‖c‖ ^ 2 * failureFrom old target m x := by
  induction m generalizing x with
  | zero => simp [failureFrom, norm_smul, mul_pow]
  | succ m ih =>
      simp only [failureFrom, map_smul, ih, mul_add]

/-- Starting in the old ground state, the actual rejected Born weight equals
the paper's Eq. (15) failure probability after at most `2m + 1` measurements. -/
theorem alternating_failure_eq (old target : E) (ho : ‖old‖ = 1)
    (ht : ‖target‖ = 1) (m : ℕ) :
    failureFrom old target m (reject target old) =
      failProb (overlap old target) m := by
  have hbranches := rejected_round_branches old target ho ht
  induction m with
  | zero => simp [failureFrom, failProb, initial_reject_mass old target ho ht]
  | succ m ih =>
      rw [failureFrom, hbranches.1, hbranches.2, failure_from_smul, failure_from_smul, ih]
      have hp : 0 ≤ overlap old target := sq_nonneg _
      have hp' : 0 ≤ 1 - overlap old target := by
        rw [← initial_reject_mass old target ho ht]
        positivity
      simp only [Complex.norm_real, Real.norm_of_nonneg hp, Real.norm_of_nonneg hp',
        failProb, keepProb, pow_succ]
      ring

/-- The Born weight of all stopped accepting histories is one minus the
failure probability, with the initial target measurement included. -/
theorem alternating_success_eq (old target : E) (ho : ‖old‖ = 1)
    (ht : ‖target‖ = 1) (m : ℕ) :
    ‖rankOne ℂ target target old‖ ^ 2 + successFrom old target m (reject target old) =
      termProb (overlap old target) m := by
  have h := success_add_failure old target ho ht m (reject target old)
  rw [alternating_failure_eq old target ho ht m] at h
  have hsplit := measurement_mass_split target old ht
  rw [ho, one_pow] at hsplit
  unfold termProb
  linarith

/-- The ideal projection procedure has the success bound of Theorem 1 over
a finite sequence of unit ground vectors with a uniform overlap lower bound.
Each success projects exactly onto the next ground line, so the product
uses conditional stage probabilities. -/
theorem preparation_success_from_projectors (V : ℕ) (state : Fin (V + 1) → E)
    (κ ε : ℝ) (hκ : 1 ≤ κ) (hV : 1 ≤ V) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hunit : ∀ t, ‖state t‖ = 1)
    (hoverlap : ∀ t : Fin V, 1 / κ ^ 2 ≤ overlap (state t.castSucc) (state t.succ)) :
    1 - ε ≤ ∏ t : Fin V,
      (‖rankOne ℂ (state t.succ) (state t.succ) (state t.castSucc)‖ ^ 2 +
       successFrom (state t.castSucc) (state t.succ)
        (innerRounds κ V ε)
        (reject (state t.succ) (state t.castSucc))) := by
  let p (t : Fin V) := overlap (state t.castSucc) (state t.succ)
  have hp (t : Fin V) : p t ≤ 1 := by
    have h := initial_reject_mass (state t.castSucc) (state t.succ)
      (hunit t.castSucc) (hunit t.succ)
    dsimp [p]
    linarith [sq_nonneg ‖reject (state t.succ) (state t.castSucc)‖]
  calc
    1 - ε ≤ ∏ t : Fin V, termProb (p t) (innerRounds κ V ε) :=
      theorem1_success_from_overlaps κ V ε p hκ hV hε hε1 hoverlap hp
    _ = _ := Finset.prod_congr rfl (fun t _ =>
      (alternating_success_eq _ _ (hunit t.castSucc) (hunit t.succ) _).symm)

end Qatlib.Papers.PEPSPrep11.MainResults.ProjectiveReadout
