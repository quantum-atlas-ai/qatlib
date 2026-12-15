/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Solvers.QlsReadoutSpec.Amplification.StoppedStageTransportLows
public import Qatlib.Concepts.Linear.Solvers.QlsReadoutSpec.ProgramModel.PaidWordSemanticsLows

@[expose] public section

/-!
# Paid coherent stages and stopping history

A finite clock resolves the stopped subspaces in the variable-time model of [Ambainis2012].
The supplied base oracles already act identically on earlier stopped subspaces. The compiled
stage conjugates one such oracle by the target reflection, preserving the earlier history
when the target commutes with the clock. The two reflections are charged as macros. The
singleton workspace is the clock used for the paid-word representation, whereas the stopping
projectors act on the data register. No stopping-time moment bound is used.
-/

namespace Qatlib.Concepts.CoherentVtaa.VtaaStages

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.QlsReadoutSpec.Amplification
open Qatlib.Concepts.QlsReadoutSpec.ProgramModel

variable {H : Type} [Fintype H] [DecidableEq H] {m : ℕ}

/-- The stop projector immediately before a stage. -/
def precedingStop (stop : Fin (m + 1) → Matrix H H ℂ) (j : Fin m) : Matrix H H ℂ :=
  stop j.castSucc

/-- A coherent clock, an orthogonal target, and callable unitary oracles already controlled
on the live sectors. -/
structure StageFrame (H : Type) [Fintype H] [DecidableEq H] (m : ℕ) where
  target : Matrix H H ℂ
  targetOrth : IsOrthogonalProjector target
  stop : Fin (m + 1) → Matrix H H ℂ
  stopNested : (∀ j, IsOrthogonalProjector (stop j)) ∧
    ∀ j k, j ≤ k → stop j * stop k = stop j
  targetCommutes : ∀ j, target * stop j = stop j * target
  base : Fin m → Matrix H H ℂ
  baseUnitary : ∀ j, base j ∈ unitaryGroup H ℂ
  baseFixesStop : ∀ j, base j * precedingStop stop j = precedingStop stop j

/-- The stop projector preceding the indicated stage. -/
def StageFrame.stopAt (f : StageFrame H m) (j : Fin m) : Matrix H H ℂ :=
  precedingStop f.stop j

/-- The bounded oracle family extended by the identity beyond its valid slots. -/
def StageFrame.baseOracles (f : StageFrame H m) (slot : ℕ) : Matrix H H ℂ :=
  if h : slot < m then f.base ⟨slot, h⟩ else 1

/-- The data operator of a stage conjugates the live oracle by the target reflection. -/
noncomputable def StageFrame.stageOp (f : StageFrame H m) (j : Fin m) : Matrix H H ℂ :=
  ReflectionAbout f.target * f.base j * ReflectionAbout f.target

/-- The executable word uses two target reflections and one stage query on the singleton clock.
Its inverse is the reverse word with adjointed instructions. -/
noncomputable def compileStage (f : StageFrame H m) (j : Fin m) (inverse : Bool) : Word H 1 :=
  let reflection := Step.known (controlled (ReflectionAbout f.target) Finset.univ)
  let forward := [reflection, .call j.val Finset.univ false, reflection]
  if inverse then wordAdjoint forward else forward

/-- The reverse word is the syntactic adjoint of the forward stage. -/
theorem compile_stage_reverse (f : StageFrame H m) (j : Fin m) :
    compileStage f j true = wordAdjoint (compileStage f j false) := rfl

/-- Both directions are legal over the same finite family of live oracle slots. -/
theorem compile_stage_legal (f : StageFrame H m) (j : Fin m) (inverse : Bool) :
    legal m (compileStage f j inverse) := by
  have hR := controlled_unitary (reflectionAbout_unitary f.targetOrth)
    (Finset.univ : Finset (Fin 1))
  have h : legal m (compileStage f j false) := by
    intro s hs
    let reflection : Step H 1 := .known (controlled (ReflectionAbout f.target) Finset.univ)
    change s ∈ [reflection, .call j.val Finset.univ false, reflection] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hR
    · exact j.isLt
    · exact hR
  cases inverse
  · exact h
  · rw [compile_stage_reverse]
    exact legal_wordAdjoint _ h

/-- Reversing the stage word implements its conjugate transpose on the full workspace. -/
theorem compile_stage_adjoint (f : StageFrame H m) (j : Fin m) :
    wordMatrix f.baseOracles (compileStage f j true) =
      (wordMatrix f.baseOracles (compileStage f j false))ᴴ := by
  rw [compile_stage_reverse, wordMatrix_wordAdjoint]

/-- Each bounded oracle slot has its specified unitary matrix. -/
theorem StageFrame.base_oracles_unitary (f : StageFrame H m) :
    ∀ j < m, f.baseOracles j ∈ unitaryGroup H ℂ := by
  intro j hj
  simpa only [StageFrame.baseOracles, dite_eq_left hj] using f.baseUnitary ⟨j, hj⟩

/-- The inverse stage recovers the input on the entire workspace. -/
theorem compile_stage_undo (f : StageFrame H m) (j : Fin m) (v : QState (Space H 1)) :
    wordMatrix f.baseOracles (compileStage f j true) *ᵥ
      (wordMatrix f.baseOracles (compileStage f j false) *ᵥ v) = v := by
  have h := Matrix.mem_unitaryGroup_iff'.mp
    (wordMatrix_unitary f.baseOracles _ f.base_oracles_unitary (compile_stage_legal f j false))
  rw [Matrix.star_eq_conjTranspose] at h
  rw [compile_stage_adjoint, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- A matrix on the only clock value acts directly on the embedded data vector. -/
private theorem controlled_clean (A : Matrix H H ℂ) (v : QState H) :
    controlled A (Finset.univ : Finset (Fin 1)) *ᵥ clean 1 (by decide) v =
      clean 1 (by decide) (A *ᵥ v) := by
  funext p
  rcases p with ⟨i, a⟩
  have ha : a = 0 := Subsingleton.elim _ _
  subst a
  simp [controlled, clean, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- With a clean workspace the forward stage implements its data operator exactly. -/
theorem compile_stage_executes (f : StageFrame H m) (j : Fin m) (v : QState H) :
    wordMatrix f.baseOracles (compileStage f j false) *ᵥ clean 1 (by decide) v =
      clean 1 (by decide) (f.stageOp j *ᵥ v) := by
  let R := controlled (ReflectionAbout f.target) (Finset.univ : Finset (Fin 1))
  have h : wordMatrix f.baseOracles (compileStage f j false) =
      R * (controlled (f.base j) Finset.univ * R) := by
    simp [compileStage, wordMatrix, StageFrame.baseOracles, j.isLt, R]
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  dsimp only [R]
  rw [
    controlled_clean, controlled_clean, controlled_clean,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, StageFrame.stageOp, Matrix.mul_assoc]

/-- A stage leaves the vector projected onto its preceding stopped subspace unchanged. -/
theorem StageFrame.stop_mul_stage (f : StageFrame H m) (j : Fin m) :
    f.stopAt j * f.stageOp j = f.stopAt j := by
  have hP : IsOrthogonalProjector (f.stopAt j) := f.stopNested.1 j.castSucc
  have hleft := ((Clause4StoppedStageTransport_answer.1 H (f.stopAt j) (f.base j) hP
    (f.baseUnitary j)).1).mp (f.baseFixesStop j)
  let R := ReflectionAbout f.target
  have hcomm : f.stopAt j * R = R * f.stopAt j := by
    change f.stop j.castSucc * R = R * f.stop j.castSucc
    simp only [R, ReflectionAbout, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, one_mul]
    rw [f.targetCommutes j.castSucc]
  calc
    f.stopAt j * f.stageOp j = R * (f.stopAt j * f.base j) * R := by
      change f.stopAt j * (R * f.base j * R) = _
      calc
        _ = (f.stopAt j * R) * f.base j * R := by noncomm_ring
        _ = _ := by rw [hcomm]; noncomm_ring
    _ = f.stopAt j := by
      rw [hleft, ← hcomm, Matrix.mul_assoc, reflectionAbout_mul_self f.targetOrth, mul_one]

/-- Every later stage preserves the projection at the earlier clock boundary. -/
theorem StageFrame.earlier_stop_mul_stage (f : StageFrame H m) (j k : Fin m)
    (hjk : j ≤ k) : f.stopAt j * f.stageOp k = f.stopAt j := by
  have h : f.stopAt j * f.stopAt k = f.stopAt j := f.stopNested.2 _ _ hjk
  calc
    f.stopAt j * f.stageOp k = (f.stopAt j * f.stopAt k) * f.stageOp k := by rw [h]
    _ = f.stopAt j := by rw [Matrix.mul_assoc, f.stop_mul_stage, h]

/-- The successive payload vectors obtained by running a prefix of the stage operators. -/
noncomputable def StageFrame.prefixState (f : StageFrame H m) (ψ : QState H) :
    (n : ℕ) → n ≤ m → QState H
  | 0, _ => ψ
  | n + 1, hn => f.stageOp ⟨n, by omega⟩ *ᵥ f.prefixState ψ n (by omega)

/-- The actual forward word for the first `n` stages. -/
noncomputable def paidPrefix (f : StageFrame H m) : (n : ℕ) → n ≤ m → Word H 1
  | 0, _ => []
  | n + 1, hn => paidPrefix f n (by omega) ++ compileStage f ⟨n, by omega⟩ false

/-- A compiled prefix uses legal slots and unitary reflection macros throughout. -/
theorem paid_prefix_legal (f : StageFrame H m) (n : ℕ) (hn : n ≤ m) :
    legal m (paidPrefix f n hn) := by
  induction n with
  | zero => intro s hs; simp [paidPrefix] at hs
  | succ n ih =>
    intro s hs
    rw [paidPrefix, List.mem_append] at hs
    exact hs.elim (ih (by omega) s) (compile_stage_legal f _ false s)

/-- Executing the paid prefix returns the corresponding payload state in the clean clock. -/
theorem paid_prefix_clean (f : StageFrame H m) (ψ : QState H) (n : ℕ) (hn : n ≤ m) :
    wordMatrix f.baseOracles (paidPrefix f n hn) *ᵥ clean 1 (by decide) ψ =
      clean 1 (by decide) (f.prefixState ψ n hn) := by
  induction n with
  | zero => simp [paidPrefix, wordMatrix, StageFrame.prefixState]
  | succ n ih =>
    rw [paidPrefix, wordMatrix_append, ← Matrix.mulVec_mulVec, ih, compile_stage_executes]
    rfl

/-- A snapshot stores the index, adjacent payload states, and reached and fresh stopped vectors. -/
structure StageSnapshot (H : Type) (m : ℕ) where
  index : Fin m
  input : QState H
  output : QState H
  stoppedBefore : QState H
  stoppedAfter : QState H
  freshlyStopped : QState H

/-- Project the stopped components of the actual prefix states without measuring. -/
noncomputable def stageSnapshot (f : StageFrame H m) (ψ : QState H) (j : Fin m) :
    StageSnapshot H m :=
  let input := f.prefixState ψ j.val (by omega)
  let output := f.prefixState ψ (j.val + 1) (by omega)
  ⟨j, input, output, f.stopAt j *ᵥ input, f.stop j.succ *ᵥ output,
    (f.stop j.succ - f.stopAt j) *ᵥ output⟩

/-- Executing a stage transports the recorded input to the recorded output. -/
theorem stage_snapshot_executes (f : StageFrame H m) (ψ : QState H) (j : Fin m) :
    wordMatrix f.baseOracles (compileStage f j false) *ᵥ
      clean 1 (by decide) (stageSnapshot f ψ j).input =
      clean 1 (by decide) (stageSnapshot f ψ j).output := by
  rw [compile_stage_executes]
  rfl

/-- The reached stopped vector is the sum of the retained history and the newly stopped part. -/
theorem stage_snapshot_stopped_split (f : StageFrame H m) (ψ : QState H) (j : Fin m) :
    (stageSnapshot f ψ j).stoppedAfter =
      (stageSnapshot f ψ j).stoppedBefore + (stageSnapshot f ψ j).freshlyStopped := by
  let v := (stageSnapshot f ψ j).input
  change f.stop j.succ *ᵥ (f.stageOp j *ᵥ v) =
    f.stopAt j *ᵥ v + (f.stop j.succ - f.stopAt j) *ᵥ (f.stageOp j *ᵥ v)
  have h : f.stopAt j *ᵥ (f.stageOp j *ᵥ v) = f.stopAt j *ᵥ v := by
    rw [Matrix.mulVec_mulVec, f.stop_mul_stage]
  rw [Matrix.sub_mulVec, h]
  abel

/-- A stopped vector present at a stage remains visible in the final paid output. -/
theorem paid_prefix_retains_history (f : StageFrame H m) (ψ : QState H) (j : Fin m) :
    f.stopAt j *ᵥ clockState f.baseOracles (paidPrefix f m (le_refl m)) ψ =
      (stageSnapshot f ψ j).stoppedBefore := by
  unfold clockState run
  rw [paid_prefix_clean]
  simp only [clean]
  change f.stopAt j *ᵥ f.prefixState ψ m (le_refl m) =
    f.stopAt j *ᵥ f.prefixState ψ j.val (Nat.le_of_lt j.isLt)
  refine Nat.le_induction (m := j.val) (P := fun n _ => ∀ hn : n ≤ m,
    f.stopAt j *ᵥ f.prefixState ψ n hn =
      f.stopAt j *ᵥ f.prefixState ψ j.val (Nat.le_of_lt j.isLt))
    (fun _ => rfl) (fun n hjn ih hn => ?_) m (Nat.le_of_lt j.isLt) (le_refl m)
  rw [StageFrame.prefixState, Matrix.mulVec_mulVec, f.earlier_stop_mul_stage j ⟨n, by omega⟩ hjn]
  exact ih (Nat.le_of_succ_le hn)

omit [Fintype H] [DecidableEq H] in
/-- Count calls to a specified slot and in a specified direction. -/
def directionalCalls {r : ℕ} (w : Word H r) (slot : ℕ) (inverse : Bool) : ℕ :=
  w.countP fun s => match s with
    | .known _ => false
    | .call i _ adj => decide (i = slot) && (adj == inverse)

omit [Fintype H] [DecidableEq H] in
/-- Directional counts add under circuit concatenation. -/
theorem directional_calls_append {r : ℕ} (w v : Word H r) (slot : ℕ) (inverse : Bool) :
    directionalCalls (w ++ v) slot inverse =
      directionalCalls w slot inverse + directionalCalls v slot inverse :=
  List.countP_append

omit [Fintype H] [DecidableEq H] in
/-- Taking the adjoint exchanges the two directional query ledgers. -/
theorem directional_calls_adjoint {r : ℕ} (w : Word H r) (slot : ℕ) (inverse : Bool) :
    directionalCalls (wordAdjoint w) slot inverse = directionalCalls w slot (!inverse) := by
  unfold directionalCalls
  rw [wordAdjoint_eq, List.countP_map, List.countP_reverse]
  apply congrArg (fun p => w.countP p)
  funext s
  cases s with
  | known _ => rfl
  | call i t adj => cases inverse <;> cases adj <;> rfl

/-- Each compiled stage makes one call in its requested direction and to its own slot only. -/
theorem compile_stage_directional_calls (f : StageFrame H m) (j : Fin m)
    (inverse requested : Bool) (slot : ℕ) :
    directionalCalls (compileStage f j inverse) slot requested =
      if j.val = slot ∧ inverse = requested then 1 else 0 := by
  cases inverse <;> cases requested <;> by_cases h : j.val = slot <;>
    simp [compileStage, wordAdjoint, directionalCalls, h]

/-- Both directions contain two known gates, each a target reflection or its adjoint. -/
theorem compile_stage_macro_count (f : StageFrame H m) (j : Fin m) (inverse : Bool) :
    gateCount (compileStage f j inverse) = 2 := by
  cases inverse <;> rfl

/-- Charge the actual directional oracle call at its dyadic price and each flag reflection at its
given macro price. -/
noncomputable def stageCharge (f : StageFrame H m) (j : Fin m) (inverse : Bool)
    (flagPrice : ℕ) : ℕ :=
  directionalCalls (compileStage f j inverse) j.val inverse * 2 ^ j.val +
    gateCount (compileStage f j inverse) * flagPrice

/-- A forward or inverse stage pays one dyadic query and two flag reflections. -/
theorem stage_charge_eq (f : StageFrame H m) (j : Fin m) (inverse : Bool) (flagPrice : ℕ) :
    stageCharge f j inverse flagPrice = 2 ^ j.val + 2 * flagPrice := by
  simp [stageCharge, compile_stage_directional_calls, compile_stage_macro_count]

end Qatlib.Concepts.CoherentVtaa.VtaaStages
