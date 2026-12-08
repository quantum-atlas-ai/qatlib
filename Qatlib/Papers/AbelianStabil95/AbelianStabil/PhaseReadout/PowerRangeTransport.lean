/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PowerAccessTrial
public import Qatlib.Papers.TruncTaylor14.PrepareSelectBinary

@[expose] public section

/-!
# Using the full source power-access range

[Kitaev1995], Theorem 1. The dyadic trial uses an initial segment of the
source address range. Embedding this segment preserves the trial action,
including the application of the full power oracle, and its query count.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open Qatlib.Papers.TruncTaylor14.PrepareSelectBinary
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The trial index when the exponent register has the full range
`[0,r]` available. -/
abbrev FullPowerTrialIndex (I : Type) (r : ℕ) := (Fin (r+1) × I) × Bool

/-- Includes the dyadic address segment in the full source register and
preserves the data and control indices. -/
def powerTrialRangeEmbedding (I : Type) (l r : ℕ) (hlr : bisectRange l ≤ r) :
    PowerTrialIndex I l ↪ FullPowerTrialIndex I r where
  toFun p := ((p.1.1.castLE (Nat.succ_le_succ hlr), p.1.2), p.2)
  inj' := by
    rintro ⟨⟨a, i⟩, b⟩ ⟨⟨c, j⟩, d⟩ h
    have ha : a = c := Fin.ext (congrArg (fun p : FullPowerTrialIndex I r => p.1.1.val) h)
    have hi : i = j := congrArg (fun p : FullPowerTrialIndex I r => p.1.2) h
    have hb : b = d := congrArg Prod.snd h
    simp [ha, hi, hb]

/-- Extends a state by zero outside the image of a basis embedding. -/
def embedPowerTrialState {I J : Type} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (v : QState I) : QState J :=
  fun y => ∑ x, if e x = y then v x else 0

/-- The embedded state agrees with the original on its encoded basis. -/
theorem embed_power_trial_state_on_image {I J : Type} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (v : QState I) (i : I) :
    embedPowerTrialState e v (e i) = v i := by
  classical
  simp [embedPowerTrialState, e.injective.eq_iff]

/-- The embedded state vanishes outside its encoded basis. -/
theorem embed_power_trial_state_off_image {I J : Type} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (v : QState I) (y : J) (hy : y ∉ Set.range e) :
    embedPowerTrialState e v y = 0 := by
  have he (x : I) : e x ≠ y := fun h => hy ⟨x, h⟩
  simp [embedPowerTrialState, he]

/-- If a target matrix has the prescribed block on the image and leaves
that image invariant, its action agrees with the embedded source action. -/
private theorem apply_gate_embedded_power_trial {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ↪ J) (U : Matrix I I ℂ) (V : Matrix J J ℂ)
    (hon : ∀ i j, V (e i) (e j) = U i j)
    (hoff : ∀ y ∉ Set.range e, ∀ x, V y (e x) = 0) (v : QState I) :
    ApplyGate V (embedPowerTrialState e v) = embedPowerTrialState e (ApplyGate U v) := by
  classical
  funext y
  have hav : ApplyGate V (embedPowerTrialState e v) y = ∑ x, V y (e x) * v x := by
    unfold ApplyGate Matrix.mulVec dotProduct embedPowerTrialState
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp
  rw [hav]
  by_cases hy : y ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hy
    rw [embed_power_trial_state_on_image]
    simp [hon, ApplyGate, Matrix.mulVec, dotProduct]
  · rw [embed_power_trial_state_off_image _ _ _ hy]
    simp [hoff y hy]

/-- Padding an ordinary trial gate acts by its original matrix on the encoded
subspace and preserves the support of embedded states. -/
private theorem apply_extend_power_trial_gate {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ↪ J) (U : Matrix I I ℂ) (v : QState I) :
    ApplyGate (extendMatrix e e.injective U) (embedPowerTrialState e v) =
      embedPowerTrialState e (ApplyGate U v) := by
  apply apply_gate_embedded_power_trial e U _ (extendMatrix_image e e.injective U)
  intro y hy x
  let E := extensionEquiv e e.injective
  have hx : E.symm (e x) = Sum.inl x := by
    apply E.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hy' : E.symm y = Sum.inr ⟨y, hy⟩ := by
    apply E.injective
    rw [Equiv.apply_symm_apply]
    rfl
  change Matrix.fromBlocks U 0 0 1 (E.symm y) (E.symm (e x)) = 0
  simp [hx, hy']

/-- The extended-register oracle is the original `U^[0,r]` with
identity on the Hadamard control. -/
def fullPowerTrialOracle {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (r : ℕ) : Matrix (FullPowerTrialIndex I r) (FullPowerTrialIndex I r) ℂ :=
  LiftGate (powerAccess U r)

/-- The actual full-range power oracle agrees with the original dyadic
query on the supported segment. -/
theorem apply_full_power_trial_oracle {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (l r : ℕ) (h : bisectRange l ≤ r) (v : QState (PowerTrialIndex I l)) :
    ApplyGate (fullPowerTrialOracle U r) (embedPowerTrialState (powerTrialRangeEmbedding I l r h) v) =
      embedPowerTrialState (powerTrialRangeEmbedding I l r h) (ApplyGate (powerTrialOracle U l) v) := by
  apply apply_gate_embedded_power_trial (powerTrialRangeEmbedding I l r h) (powerTrialOracle U l) _
  · rintro ⟨⟨a, i⟩, b⟩ ⟨⟨c, j⟩, d⟩
    simp only [fullPowerTrialOracle, powerTrialOracle, LiftGate, tensorGate_apply,
      powerAccess, Matrix.of_apply, powerTrialRangeEmbedding, Function.Embedding.coeFn_mk]
    have he : a.castLE (Nat.succ_le_succ h) = c.castLE (Nat.succ_le_succ h) ↔ a = c := by
      constructor
      · intro hc
        exact Fin.ext (congrArg (fun x : Fin (r+1) => x.val) hc)
      · rintro rfl
        rfl
    simp only [he, Fin.val_castLE]
  · rintro ⟨⟨a, i⟩, b⟩ ha ⟨⟨c, j⟩, d⟩
    have he : a ≠ c.castLE (Nat.succ_le_succ h) := by
      intro hc
      apply ha
      exact ⟨((c,i),b), by subst a; rfl⟩
    simp [fullPowerTrialOracle, LiftGate, tensorGate_apply, powerAccess, powerTrialRangeEmbedding, he]

/-- The embedded word uses the full source power oracle in place of the
dyadic-range oracle. Its action on the encoded state is unchanged. -/
theorem run_full_power_trial_word {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (l r : ℕ) (h : bisectRange l ≤ r)
    (C : Circuit (PowerTrialIndex I l)) (v : QState (PowerTrialIndex I l)) :
    let e := powerTrialRangeEmbedding I l r h
    Run (fullPowerTrialOracle U r) (extendWord e e.injective C) (embedPowerTrialState e v) =
      embedPowerTrialState e (Run (powerTrialOracle U l) C v) := by
  induction C generalizing v with
  | nil => rfl
  | cons step C ih =>
    cases step with
    | gate G =>
      simp only [extendWord, List.map_cons, extendStep, Run]
      change Run (fullPowerTrialOracle U r)
        (extendWord (powerTrialRangeEmbedding I l r h) (powerTrialRangeEmbedding I l r h).injective C)
        (ApplyGate (extendMatrix _ _ G) (embedPowerTrialState _ v)) = _
      rw [apply_extend_power_trial_gate, ih]
    | query =>
      simp only [extendWord, List.map_cons, extendStep, Run]
      change Run (fullPowerTrialOracle U r)
        (extendWord (powerTrialRangeEmbedding I l r h) (powerTrialRangeEmbedding I l r h).injective C)
        (ApplyGate (fullPowerTrialOracle U r) (embedPowerTrialState _ v)) = _
      rw [apply_full_power_trial_oracle, ih]

/-- The Boolean measurement law is invariant under extending the power
address, since the embedded state vanishes on the unused basis indices. -/
theorem born_prob_embed_power_trial_control {I : Type} [Fintype I] [DecidableEq I]
    (l r : ℕ) (h : bisectRange l ≤ r) (v : QState (PowerTrialIndex I l)) (b : Bool) :
    (∑ p : Fin (r+1) × I, BornProb
      (embedPowerTrialState (powerTrialRangeEmbedding I l r h) v) (p,b)) =
      ∑ p : Fin (bisectRange l + 1) × I, BornProb v (p,b) := by
  let e := powerTrialRangeEmbedding I l r h
  let eBase : (Fin (bisectRange l + 1) × I) ↪ (Fin (r+1) × I) :=
    ⟨fun x => (e (x,false)).1, by
      intro x y hxy
      exact congrArg Prod.fst (e.injective (Prod.ext hxy rfl))⟩
  let E := extensionEquiv eBase eBase.injective
  let w := embedPowerTrialState e v
  let mass : Fin (r+1) × I → ℝ := fun p => BornProb w (p,b)
  change (∑ p, mass p) = _
  rw [← Fintype.sum_equiv E (fun p => mass (E p)) mass (fun _ => rfl), Fintype.sum_sum_type]
  have hin (x : Fin (bisectRange l + 1) × I) :
      mass (E (Sum.inl x)) = BornProb v (x,b) := by
    change BornProb w (e (x,b)) = _
    unfold BornProb w
    rw [embed_power_trial_state_on_image]
  have hout (z : {x : Fin (r+1) × I // x ∉ Set.range eBase}) :
      mass (E (Sum.inr z)) = 0 := by
    have hz : (z.val,b) ∉ Set.range e := by
      rintro ⟨x,hx⟩
      apply z.property
      exact ⟨x.1, congrArg Prod.fst hx⟩
    change BornProb w (z.val,b) = 0
    unfold BornProb w
    rw [embed_power_trial_state_off_image _ _ _ hz, norm_zero]
    norm_num
  simp only [hin, hout, Finset.sum_const_zero, add_zero]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
