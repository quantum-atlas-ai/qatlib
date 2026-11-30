/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Entanglement-assisted quantum rounds

The parties start in a joint unit vector, independent of their inputs. Each sender applies a
local complex-linear isometry to split off a register of dimension `2^q` and transfers that
register to the other party. The schedule fixes the sender and qubit count at each step. One
party reads the final outcome register in the computational basis after a local isometry.
Private registers retain any environment used by these isometries. This is a finite pure-state
model with fixed schedules and a single designated output party on each branch.
-/

namespace Qatlib.Concepts.HybridComm

open scoped BigOperators

/-- The complex Euclidean isometry induced by a bijection of basis labels. -/
noncomputable def basisRelabel {A B : Type} [Fintype A] [Fintype B] (e : B ≃ A) :
    EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toFun v := WithLp.toLp 2 (fun b => v (e b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ b, ‖v (e b)‖ ^ 2) = Real.sqrt (∑ a, ‖v a‖ ^ 2)
    exact congrArg Real.sqrt (e.sum_comp (fun a => ‖v a‖ ^ 2))

/-- A basis permutation acts on an amplitude by substituting its basis index. -/
@[simp] theorem basis_relabel_apply {A B : Type} [Fintype A] [Fintype B] (e : B ≃ A)
    (v : EuclideanSpace ℂ A) (b : B) : basisRelabel e v b = v (e b) :=
  rfl

/-- A normalized joint amplitude vector on two finite registers. -/
structure JointState (A B : Type) [Fintype A] [Fintype B] where
  amplitude : A × B → ℂ
  normalized : ∑ p, ‖amplitude p‖ ^ 2 = 1

namespace JointState

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- The normalization is the unit-norm condition in complex Euclidean space. -/
theorem norm_eq_one (ψ : JointState A B) :
    ‖(WithLp.toLp 2 ψ.amplitude : EuclideanSpace ℂ (A × B))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ p, ‖ψ.amplitude p‖ ^ 2) = 1
  rw [ψ.normalized, Real.sqrt_one]

/-- Reindex joint amplitudes along a bijection of basis labels. -/
noncomputable def relabel (ψ : JointState A B) (e : C × D ≃ A × B) : JointState C D where
  amplitude p := ψ.amplitude (e p)
  normalized := (e.sum_comp (fun p => ‖ψ.amplitude p‖ ^ 2)).trans ψ.normalized

/-- Apply a local isometry on the left register, retaining every right-register slice. -/
noncomputable def applyLeft (ψ : JointState A B)
    (U : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ C) : JointState C B where
  amplitude p := U (WithLp.toLp 2 (fun a => ψ.amplitude (a, p.2))) p.1
  normalized := by
    have hs (b : B) :
        ∑ c, ‖U (WithLp.toLp 2 (fun a => ψ.amplitude (a, b))) c‖ ^ 2 =
          ∑ a, ‖ψ.amplitude (a, b)‖ ^ 2 := by
      let v : EuclideanSpace ℂ A := WithLp.toLp 2 (fun a => ψ.amplitude (a, b))
      change ∑ c, ‖U v c‖ ^ 2 = ∑ a, ‖v a‖ ^ 2
      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, U.norm_map]
    rw [Fintype.sum_prod_type_right]
    simp_rw [hs]
    simpa only [Fintype.sum_prod_type_right] using ψ.normalized

/-- Measure the left register in its basis and sum out the remaining workspace. -/
noncomputable def probability (ψ : JointState A B) (a : A) : ℝ :=
  ∑ b, ‖ψ.amplitude (a, b)‖ ^ 2

/-- Each measured outcome has nonnegative Born probability. -/
theorem probability_nonneg (ψ : JointState A B) (a : A) : 0 ≤ ψ.probability a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The probabilities of all basis outcomes sum to one. -/
theorem sum_probability (ψ : JointState A B) : ∑ a, ψ.probability a = 1 := by
  exact (Fintype.sum_prod_type (fun p : A × B => ‖ψ.amplitude p‖ ^ 2)).symm.trans
    ψ.normalized

/-- Each measured outcome has Born probability at most one. -/
theorem probability_le_one (ψ : JointState A B) (a : A) : ψ.probability a ≤ 1 := by
  rw [← ψ.sum_probability]
  exact Finset.single_le_sum (fun i _ => ψ.probability_nonneg i) (Finset.mem_univ a)

end JointState

/-- The wire basis for a message of `q` qubits. -/
abbrev Wire (q : ℕ) := Fin (2 ^ q)

/-- An input-dependent local isometry encoding the sender's workspace and a message. -/
abbrev Encoder (X : Type) (a a' q : ℕ) :=
  X → EuclideanSpace ℂ (Fin a) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin a' × Wire q)

/-- A local readout isometry into private workspace and an outcome register. -/
abbrev Readout (X O : Type) [Fintype O] (a d : ℕ) :=
  X → EuclideanSpace ℂ (Fin a) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d × O)

/-- A real probability mass function on a finite outcome alphabet. -/
structure OutcomeLaw (O : Type) [Fintype O] where
  prob : O → ℝ
  nonneg : ∀ o, 0 ≤ prob o
  total : ∑ o, prob o = 1

namespace OutcomeLaw

variable {O : Type} [Fintype O]

/-- The probability of an outcome different from the prescribed answer. -/
noncomputable def error (L : OutcomeLaw O) (answer : O) : ℝ :=
  1 - L.prob answer

/-- Error probabilities lie in the unit interval. -/
theorem error_bounds (L : OutcomeLaw O) (answer : O) :
    0 ≤ L.error answer ∧ L.error answer ≤ 1 := by
  have h : L.prob answer ≤ 1 := by
    rw [← L.total]
    exact Finset.single_le_sum (fun i _ => L.nonneg i) (Finset.mem_univ answer)
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (L.nonneg answer)⟩

end OutcomeLaw

/-- The distribution obtained by reading the left register and forgetting the right. -/
noncomputable def JointState.readoutLaw {A B : Type} [Fintype A] [Fintype B]
    (ψ : JointState A B) : OutcomeLaw A :=
  ⟨ψ.probability, ψ.probability_nonneg, ψ.sum_probability⟩

/-- A finite schedule indexed by the current private dimensions. A send moves the
entire message tensor factor to the receiver. An output ends the schedule. -/
inductive QuantumRounds (X Y O : Type) [Fintype O] : ℕ → ℕ → Type where
  | aliceSend {a b a' q : ℕ} (send : Encoder X a a' q)
      (next : QuantumRounds X Y O a' (b * 2 ^ q)) : QuantumRounds X Y O a b
  | bobSend {a b b' q : ℕ} (send : Encoder Y b b' q)
      (next : QuantumRounds X Y O (a * 2 ^ q) b') : QuantumRounds X Y O a b
  | aliceOutput {a b d : ℕ} (read : Readout X O a d) : QuantumRounds X Y O a b
  | bobOutput {a b d : ℕ} (read : Readout Y O b d) : QuantumRounds X Y O a b

namespace QuantumRounds

variable {X Y O : Type} [Fintype O] {a b : ℕ}

/-- The ordered quantum message lengths, excluding the local final readout. -/
def messageLengths : {a b : ℕ} → QuantumRounds X Y O a b → List ℕ
  | _, _, .aliceSend (q := q) _ next | _, _, .bobSend (q := q) _ next =>
    q :: next.messageLengths
  | _, _, .aliceOutput _ | _, _, .bobOutput _ => []

/-- Reassociate basis labels when Alice transfers her outgoing message to Bob.
Bob's resulting basis is ordered as his previous basis followed by the message. -/
def aliceTransfer (a b q : ℕ) :
    Fin a × Fin (b * 2 ^ q) ≃ (Fin a × Wire q) × Fin b :=
  { toFun := fun (i, j) =>
      let (k, m) := finProdFinEquiv.symm j
      ((i, m), k)
    invFun := fun ((i, m), k) => (i, finProdFinEquiv (k, m))
    left_inv := by
      rintro ⟨i, j⟩
      change (i, finProdFinEquiv (finProdFinEquiv.symm j)) = (i, j)
      rw [Equiv.apply_symm_apply]
    right_inv := by
      rintro ⟨⟨i, m⟩, k⟩
      simp }

/-- Order the output basis first and the two workspaces second. -/
def outputOrder (d b : ℕ) : O × (Fin d × Fin b) ≃ (Fin d × O) × Fin b :=
  { toFun := fun (o, (i, j)) => ((i, o), j)
    invFun := fun ((i, o), j) => (o, (i, j))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Execute the schedule by local isometries, register transfers and local Born readout. -/
noncomputable def run (x : X) (y : Y) :
    {a b : ℕ} → QuantumRounds X Y O a b → JointState (Fin a) (Fin b) →
      OutcomeLaw O
  | _, _, .aliceSend (a' := a') (q := q) send next, ψ =>
    next.run x y ((ψ.applyLeft (send x)).relabel (aliceTransfer a' _ q))
  | _, _, .bobSend (b' := b') (q := q) send next, ψ =>
    let afterBob := (ψ.relabel (Equiv.prodComm _ _)).applyLeft (send y)
    let transferred := afterBob.relabel (aliceTransfer b' _ q)
    next.run x y (transferred.relabel (Equiv.prodComm _ _))
  | _, _, .aliceOutput (d := d) read, ψ =>
    ((ψ.applyLeft (read x)).relabel (outputOrder d _)).readoutLaw
  | _, _, .bobOutput (d := d) read, ψ =>
    let afterBob := (ψ.relabel (Equiv.prodComm _ _)).applyLeft (read y)
    (afterBob.relabel (outputOrder d _)).readoutLaw

variable {X' Y' : Type}

/-- Precompose every local operation with the corresponding party's input map. -/
def comap (f : X' → X) (g : Y' → Y) :
    {a b : ℕ} → QuantumRounds X Y O a b → QuantumRounds X' Y' O a b
  | _, _, .aliceSend send next => .aliceSend (send ∘ f) (next.comap f g)
  | _, _, .bobSend send next => .bobSend (send ∘ g) (next.comap f g)
  | _, _, .aliceOutput read => .aliceOutput (read ∘ f)
  | _, _, .bobOutput read => .bobOutput (read ∘ g)

/-- Local input substitutions leave the complete message schedule unchanged. -/
@[simp] theorem message_lengths_comap (R : QuantumRounds X Y O a b)
    (f : X' → X) (g : Y' → Y) : (R.comap f g).messageLengths = R.messageLengths := by
  induction R <;> simp [comap, messageLengths, *]

/-- The substituted schedule produces exactly the original law at the mapped inputs. -/
@[simp] theorem run_comap (R : QuantumRounds X Y O a b) (f : X' → X) (g : Y' → Y)
    (x : X') (y : Y') (ψ : JointState (Fin a) (Fin b)) :
    (R.comap f g).run x y ψ = R.run (f x) (g y) ψ := by
  induction R <;> simp [comap, run, *, Function.comp_def]

end QuantumRounds
end Qatlib.Concepts.HybridComm
