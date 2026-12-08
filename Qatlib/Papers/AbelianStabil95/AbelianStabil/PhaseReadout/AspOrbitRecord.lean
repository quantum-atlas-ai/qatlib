/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCoordinateLabels
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.SourcePermutationPowerReadout

@[expose] public section

/-!
# The actual orbit-input record distribution

[Kitaev1995], Section 4, Equation (18). A single orbit input is retained
across all measured coordinate trials. The branch map of each trial
acts diagonally in the orbit character basis. Orthogonality gives
the uniform mixture of joint record rows when the input is the
starting point of the orbit.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Fixed circuit execution distributes over the sum of two input amplitudes. -/
private theorem asp_run_add {E : Type} [Fintype E] [DecidableEq E]
    (O : Matrix E E ℂ) (C : Circuit E) (x y : QState E) :
    Run O C (x + y) = Run O C x + Run O C y := by
  induction C generalizing x y with
  | nil => rfl
  | cons g C ih =>
    cases g <;> simp only [Run, ApplyGate, Matrix.mulVec_add, ih]

/-- Fixed circuit execution preserves complex amplitude scaling. -/
private theorem asp_run_smul {E : Type} [Fintype E] [DecidableEq E]
    (O : Matrix E E ℂ) (C : Circuit E) (t : ℂ) (x : QState E) :
    Run O C (t • x) = t • Run O C x := by
  induction C generalizing x with
  | nil => rfl
  | cons g C ih =>
    cases g <;> simp only [Run, ApplyGate, Matrix.mulVec_smul, ih]

/-- The unnormalized data amplitude left after one actual trial
returns its specified control bit. The cleaned address is suppressed. -/
def aspTrialBranch {E : Type} [Fintype E] [DecidableEq E] (U : Matrix E E ℂ)
    (l s : ℕ) (j : Fin l) (m : Fin (s+s)) (b : Bool) : QState E →ₗ[ℂ] QState E where
  toFun ψ := fun i => Run (powerTrialOracle U l) (multiscalePowerTrial E l s j m)
    (cleanExponentState l (TensorState ψ (Ket false))) ((0,i),b)
  map_add' x y := by
    have h : cleanExponentState l (TensorState (x+y) (Ket false)) =
        cleanExponentState l (TensorState x (Ket false)) +
          cleanExponentState l (TensorState y (Ket false)) := by
      funext ⟨⟨e,i⟩,c⟩
      by_cases he : e = 0 <;> simp [cleanExponentState, TensorState, he, add_mul]
    funext i
    simp only [h, asp_run_add, Pi.add_apply]
  map_smul' t x := by
    have h : cleanExponentState l (TensorState (t • x) (Ket false)) =
        t • cleanExponentState l (TensorState x (Ket false)) := by
      funext ⟨⟨e,i⟩,c⟩
      by_cases he : e = 0 <;> simp [cleanExponentState, TensorState, he, mul_assoc]
    funext i
    simp only [h, asp_run_smul, Pi.smul_apply, RingHom.id_apply]

/-- Restricting the actual full-range trial to its recorded outcome
returns exactly the stated branch map on the same data input. -/
theorem asp_trial_branch_full {E : Type} [Fintype E] [DecidableEq E]
    (U : Matrix E E ℂ) (l r s : ℕ) (h : bisectRange l ≤ r)
    (j : Fin l) (m : Fin (s+s)) (b : Bool) (ψ : QState E) (i : E) :
    let e := powerTrialRangeEmbedding E l r h
    aspTrialBranch U l s j m b ψ i =
      Run (fullPowerTrialOracle U r) (fullMultiscalePowerTrial E l r s h j m)
        (embedPowerTrialState e (cleanExponentState l (TensorState ψ (Ket false))))
        (e ((0,i),b)) := by
  simp only [fullMultiscalePowerTrial, run_full_power_trial_word, embed_power_trial_state_on_image]
  rfl

/-- A single trial's branch multiplies a fixed eigenstate by its
Hadamard control amplitude, preserving the actual data eigenstate. -/
theorem asp_trial_branch_eigen {E : Type} [Fintype E] [DecidableEq E]
    (U : Matrix E E ℂ) (ψ : QState E) (φ : ℝ) (l s : ℕ)
    (hU : U *ᵥ ψ = eigenPhase φ • ψ) (j : Fin l) (m : Fin (s+s)) (b : Bool) :
    aspTrialBranch U l s j m b ψ =
      hadamardTestBitState (runPhase ((2 : ℝ)^j.val * φ) s m) b • ψ := by
  have hphase :
      eigenPhase ((2 : ℝ)^j.val * φ + if decide (s ≤ m.val) then 1 / 4 else 0) =
        runPhase ((2 : ℝ)^j.val * φ) s m := by
    by_cases hm : m.val < s
    · simp [runPhase, hm, Nat.not_le_of_lt hm]
    · simp [runPhase, hm, Nat.le_of_not_gt hm]
  funext i
  change Run (powerTrialOracle U l) (powerTrialWord E l j (decide (s ≤ m.val)))
    (cleanExponentState l (TensorState ψ (Ket false))) ((0,i),b) = _
  rw [power_trial_word_eigenstate U ψ φ l j _ hU, hphase]
  simp only [cleanExponentState, ite_true, TensorState, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- Composing the successive measurement branches without
reinitializing the data register. -/
def aspRecordBranch {E T : Type} (B : T → QState E →ₗ[ℂ] QState E) :
    List T → QState E →ₗ[ℂ] QState E
  | [] => LinearMap.id
  | t :: ts => (aspRecordBranch B ts).comp (B t)

/-- The successive measurement branch multiplies the eigenstate
amplitudes, with one factor for every observed outcome. -/
private theorem asp_record_branch_eigen {E T : Type} (B : T → QState E →ₗ[ℂ] QState E)
    (v : QState E) (c : T → ℂ) (h : ∀ t, B t v = c t • v) (ts : List T) :
    aspRecordBranch B ts v = (ts.map c).prod • v := by
  induction ts with
  | nil => simp [aspRecordBranch]
  | cons t ts ih =>
    simp only [aspRecordBranch, LinearMap.comp_apply, h, map_smul, ih, List.map_cons,
      List.prod_cons, mul_smul]

/-- The joint branch map runs one actual addressed trial for each
coordinate, scale, and repetition, and projects each observed bit. -/
def aspOrbitRecordBranch {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (l s : ℕ) (ω : Fin k → MultiscalePhaseRecord l s) :
    QState (AspSourceQuotient k a) →ₗ[ℂ] QState (AspSourceQuotient k a) :=
  aspRecordBranch (fun t : Fin k × Fin l × Fin (s+s) =>
    aspTrialBranch (permMatrix (aspSourceCoordinatePerm k a t.1)) l s t.2.1 t.2.2 (ω t.1 t.2.1 t.2.2))
    Finset.univ.toList

/-- The unnormalized joint branch on a character produces the product
of the control amplitudes times the same character. -/
theorem asp_orbit_record_branch_eigen {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (l s : ℕ) (ω : Fin k → MultiscalePhaseRecord l s)
    (χ : AddChar (AspSourceQuotient k a) ℂ) :
    aspOrbitRecordBranch a l s ω (orbitFourierVec (AspSourceQuotient k a) χ) =
      (∏ j : Fin k, ∏ d : Fin l, ∏ m : Fin (s+s),
        hadamardTestBitState (runPhase ((2 : ℝ)^d.val * (aspSourceCharacterLabel a χ j : ℝ)) s m)
          (ω j d m)) • orbitFourierVec (AspSourceQuotient k a) χ := by
  let c := fun t : Fin k × Fin l × Fin (s+s) =>
    hadamardTestBitState (runPhase ((2 : ℝ)^t.2.1.val * (aspSourceCharacterLabel a χ t.1 : ℝ)) s t.2.2)
      (ω t.1 t.2.1 t.2.2)
  unfold aspOrbitRecordBranch
  rw [asp_record_branch_eigen _ _ c ?_, ← List.prod_toFinset c (Finset.nodup_toList _),
    Finset.toList_toFinset, Fintype.prod_prod_type]
  · simp_rw [Fintype.prod_prod_type]
  · intro ⟨j,d,m⟩
    have he := asp_source_coordinate_eigen a j χ
    rw [asp_source_label_eigenphase a χ j] at he
    exact asp_trial_branch_eigen _ _ _ l s he d m (ω j d m)

/-- The coordinate record on the actual orbit input satisfies the
composite probability formula, using the physical conditional laws. -/
theorem asp_orbit_record_mixture {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (l r s : ℕ) (h : bisectRange l ≤ r) (ω : Fin k → MultiscalePhaseRecord l s) :
    let E := AspSourceQuotient k a
    (∑ i : E, ‖aspOrbitRecordBranch a l s ω (Ket (0 : E)) i‖^2) =
      (Fintype.card E : ℝ)⁻¹ * ∑ χ : AddChar E ℂ,
        ∏ j : Fin k, fullMultiscalePowerRecordMass (permMatrix (aspSourceCoordinatePerm k a j))
          (orbitFourierVec E χ) l r s h (ω j) := by
  let E := AspSourceQuotient k a
  let q : ℝ := Fintype.card E
  let d : ℂ := ((Real.sqrt q)⁻¹ : ℝ)
  let coeff := fun χ : AddChar E ℂ => ∏ j : Fin k, ∏ t : Fin l, ∏ m : Fin (s+s),
    hadamardTestBitState (runPhase ((2 : ℝ)^t.val * (aspSourceCharacterLabel a χ j : ℝ)) s m) (ω j t m)
  have hket : Ket (0 : E) = ∑ χ : AddChar E ℂ, d • orbitFourierVec E χ := by
    refine (orbitFourierBasisSubgoal E).2.2.symm.trans ?_
    apply Finset.sum_congr rfl
    intro χ _
    funext i
    rfl
  have hq : 0 ≤ q := by positivity
  have hd : ‖d‖^2 = q⁻¹ := by
    change ‖(((Real.sqrt q)⁻¹ : ℝ) : ℂ)‖^2 = q⁻¹
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg q),
      inv_pow, Real.sq_sqrt hq]
  change (∑ i : E, ‖aspOrbitRecordBranch a l s ω (Ket (0 : E)) i‖^2) = _
  rw [hket, map_sum]
  simp only [map_smul]
  have hweighted :
      (∑ χ : AddChar E ℂ, d • aspOrbitRecordBranch a l s ω (orbitFourierVec E χ)) =
        ∑ χ : AddChar E ℂ, (d * coeff χ) • orbitFourierVec E χ := by
    apply Finset.sum_congr rfl
    intro χ _
    exact (congrArg (d • ·) (asp_orbit_record_branch_eigen a l s ω χ)).trans
      (mul_smul d (coeff χ) (orbitFourierVec E χ)).symm
  rw [hweighted]
  change (∑ i : E, ‖(∑ χ : AddChar E ℂ, (d * coeff χ) • orbitFourierVec E χ) i‖^2) = _
  rw [sum_norm_sq_orthonormal _ _ (orbitFourierBasisSubgoal E).1, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [norm_mul, mul_pow, hd]
  congr 1
  simp only [coeff, norm_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  have he := asp_source_coordinate_eigen a j χ
  rw [asp_source_label_eigenphase a χ j] at he
  rw [full_multiscale_power_record_mass_eq, multiscale_power_record_law _ _ _ l s
    (asp_source_character_normalized a χ) he]
  change _ = ∏ t : Fin l, ∏ m : Fin (s+s),
    (runDist ((2 : ℝ)^t.val * (aspSourceCharacterLabel a χ j : ℝ)) s m).prob (ω j t m)
  simp only [runDist_prob, BornProb]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
