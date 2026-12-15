/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicTrialAmplitudes
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# The source trials on distinct coherent record wires

[Kitaev1995], Sections 3.2 and 5. The existing actual trial word
is lifted to the chosen record wire and the common clean exponent
and data registers. Repetition acts on distinct fresh wires.
The resulting matrix word realizes the coherent trial amplitudes.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The scale and repetition of an individual fresh phase trial. -/
abbrev TrialPosition (l s : ℕ) := Fin l × Fin (s+s)

/-- One exponent register and data register together with all fresh trial bits. -/
abbrev TrialBankIndex (E : Type) (l s : ℕ) :=
  (Fin (bisectRange l+1) × E) × (TrialPosition l s → Bool)

/-- Separate the selected record wire from every other wire. -/
def trialBankSplit (E : Type) {l s : ℕ} (t : TrialPosition l s) :
    PowerTrialIndex E l × ({j : TrialPosition l s // j ≠ t} → Bool) ≃ TrialBankIndex E l s where
  toFun z := (z.1.1, fun j => if h : j = t then z.1.2 else z.2 ⟨j,h⟩)
  invFun z := ((z.1,z.2 t), fun j => z.2 j.1)
  left_inv z := by
    refine Prod.ext (Prod.ext rfl (by simp)) ?_
    funext j
    exact dite_eq_right j.2
  right_inv z := by
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j = t
    · subst j
      simp
    · simp [h]

/-- Lift one actual source trial word into its addressed record wire. -/
def coherentTrialMatrix {E : Type} [Fintype E] [DecidableEq E]
    (U : Matrix E E ℂ) {l s : ℕ} (t : TrialPosition l s) :
    Matrix (TrialBankIndex E l s) (TrialBankIndex E l s) ℂ :=
  relabelGate (trialBankSplit E t)
    (TensorGate (Denote (powerTrialOracle U l) (multiscalePowerTrial E l s t.1 t.2)) 1)

/-- A clean exponent input and a family of record states, with
one state for each addressed wire. -/
def trialBankProductState {E : Type} {l s : ℕ} (v : QState E)
    (states : TrialPosition l s → QState Bool) : QState (TrialBankIndex E l s) :=
  fun z => if z.1.1 = 0 then v z.1.2 * ∏ t, states t (z.2 t) else 0

/-- In the selected-wire indexing, the product state is a trial
input tensored with all other record wires. -/
private theorem trial_bank_product_split {E : Type} {l s : ℕ}
    (v : QState E) (states : TrialPosition l s → QState Bool) (t : TrialPosition l s) :
    trialBankProductState v states = relabelState (trialBankSplit E t)
      (TensorState (cleanExponentState l (TensorState v (states t)))
        (fun rest => ∏ j : {j : TrialPosition l s // j ≠ t}, states j.val (rest j))) := by
  funext x
  obtain ⟨⟨p,rest⟩,rfl⟩ := (trialBankSplit E t).surjective x
  rw [relabelState_apply, Equiv.symm_apply_apply]
  simp only [trialBankProductState, TensorState, cleanExponentState]
  let ω := (trialBankSplit E t (p,rest)).2
  have ht : ω t = p.2 := by simp [ω, trialBankSplit]
  have hrest (j : {j : TrialPosition l s // j ≠ t}) : ω j.val = rest j := by
    simp [ω, trialBankSplit, j.2]
  change (if p.1.1 = 0 then v p.1.2 * ∏ j, states j (ω j) else 0) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ t, ht]
  simp_rw [hrest]
  by_cases hp : p.1.1 = 0 <;> simp [hp, mul_assoc]

/-- The qubit state imprinted by the physical sine or cosine
trial at this scale and repetition. -/
def coherentTrialBitState {l s : ℕ} (φ : ℝ) (t : TrialPosition l s) : QState Bool :=
  hadamardTestBitState (runPhase ((2 : ℝ)^t.1.val*φ) s t.2)

/-- The actual lifted matrix writes the selected fresh qubit
coherently, preserving the eigenstate, the other record wires
and the zero-encoded exponent scratch. -/
theorem coherent_trial_matrix_writes_fresh {E : Type} [Fintype E] [DecidableEq E] {l s : ℕ}
    (U : Matrix E E ℂ) (v : QState E) (φ : ℝ)
    (heig : U *ᵥ v = eigenPhase φ • v)
    (states : TrialPosition l s → QState Bool)
    (t : TrialPosition l s) (hz : states t = Ket false) :
    ApplyGate (coherentTrialMatrix U t) (trialBankProductState v states) =
      trialBankProductState v (Function.update states t (coherentTrialBitState φ t)) := by
  rw [trial_bank_product_split v states t, coherentTrialMatrix, applyGate_relabelGate,
    applyGate_tensorGate, applyGate_one, ← run_denote, hz]
  have hphase :
      eigenPhase ((2 : ℝ)^t.1.val*φ + if decide (s ≤ t.2.val) then 1/4 else 0) =
        runPhase ((2 : ℝ)^t.1.val*φ) s t.2 := by
    by_cases h : t.2.val < s
    · simp [runPhase, h, Nat.not_le_of_lt h]
    · simp [runPhase, h, Nat.le_of_not_gt h]
  rw [multiscalePowerTrial, power_trial_word_eigenstate U v φ l t.1 _ heig, hphase,
    trial_bank_product_split v (Function.update states t (coherentTrialBitState φ t)) t]
  simp only [Function.update_self, coherentTrialBitState]
  have hrest : (fun rest : {j : TrialPosition l s // j ≠ t} → Bool =>
      ∏ j : {j : TrialPosition l s // j ≠ t}, states j.val (rest j)) =
      (fun rest => ∏ j : {j : TrialPosition l s // j ≠ t},
        Function.update states t (hadamardTestBitState (runPhase ((2 : ℝ)^t.1.val*φ) s t.2))
          j.val (rest j)) := by
    funext rest
    apply Finset.prod_congr rfl
    intro j _
    rw [Function.update_of_ne j.2]
  rw [hrest]

/-- Execute the addressed source matrices while retaining all record qubits. -/
def coherentTrialBankRun {E : Type} [Fintype E] [DecidableEq E]
    (U : Matrix E E ℂ) {l s : ℕ} :
    List (TrialPosition l s) → QState (TrialBankIndex E l s) → QState (TrialBankIndex E l s)
  | [], v => v
  | t :: ts, v => coherentTrialBankRun U ts (ApplyGate (coherentTrialMatrix U t) v)

/-- A word on distinct fresh positions writes exactly the indicated
tensor factors and preserves the rest of the full register state. -/
theorem coherent_trial_bank_run_spec {E : Type} [Fintype E] [DecidableEq E] {l s : ℕ}
    (U : Matrix E E ℂ) (v : QState E) (φ : ℝ)
    (heig : U *ᵥ v = eigenPhase φ • v) (ts : List (TrialPosition l s)) (hts : ts.Nodup)
    (states : TrialPosition l s → QState Bool) (hz : ∀ t ∈ ts, states t = Ket false) :
    coherentTrialBankRun U ts (trialBankProductState v states) =
      trialBankProductState v (fun t => if t ∈ ts then coherentTrialBitState φ t else states t) := by
  induction ts generalizing states with
  | nil => simp [coherentTrialBankRun]
  | cons t ts ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hts
    have hzero (j : TrialPosition l s) (hj : j ∈ ts) :
        Function.update states t (coherentTrialBitState φ t) j = Ket false := by
      have hne : j ≠ t := fun he => hnot (he ▸ hj)
      rw [Function.update_of_ne hne]
      exact hz j (List.mem_cons_of_mem _ hj)
    simp only [coherentTrialBankRun, coherent_trial_matrix_writes_fresh U v φ heig states t
      (hz t (List.mem_cons_self ..))]
    rw [ih htail _ hzero]
    congr 1
    funext j
    by_cases he : j = t
    · subst j
      simp [hnot]
    · simp [he]

/-- The source word with one actual trial per record wire
realizes the exact coherent branch amplitude at its clean
scratch address. -/
theorem coherent_trial_bank_at_zero {E : Type} [Fintype E] [DecidableEq E] {l s : ℕ}
    (U : Matrix E E ℂ) (v : QState E) (φ : ℝ) (heig : U *ᵥ v = eigenPhase φ • v)
    (i : E) (ω : MultiscalePhaseRecord l s) :
    coherentTrialBankRun U (Finset.univ.toList : List (TrialPosition l s))
      (trialBankProductState v (fun _ => Ket false)) ((0,i), fun t => ω t.1 t.2) =
        cyclicCoherentTrialRecord U l s v (i,ω) := by
  rw [coherent_trial_bank_run_spec U v φ heig _ (Finset.nodup_toList _) _ (fun _ _ => rfl),
    cyclic_coherent_trial_record_factor U l s v φ heig i ω]
  simp only [trialBankProductState, ite_true, Finset.mem_toList, Finset.mem_univ, ite_true,
    coherentTrialBitState, Fintype.prod_prod_type]
  exact mul_comm _ _

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
