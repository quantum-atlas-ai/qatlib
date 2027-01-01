/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalWiring
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalError

@[expose] public section

/-!
# Postponing the signal and bath traces

Every location has its own copy of the actual signal workspace. No
workspace reset or exact return to a prepared state is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TensorRegisters.RegisterModel

variable {D m : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- A complete pulse operator, before the clean initialization is multiplied in. -/
abbrev Pulse (J : Type) (D : ℕ) :=
  Matrix (Host (J × Fin D × Fin 2)) (Host (J × Fin D × Fin 2)) ℂ

/-- The same unitary word acting on a system-first register. -/
def wired (U : Pulse J D) := Matrix.reindex (wire D J).symm (wire D J).symm U

omit [DecidableEq J] in
/-- Tracing over the wired register performs every auxiliary trace and the bath trace. -/
theorem wire_discard (X : Pulse J D) : (wired X).traceRight = (discard X).traceRight := by
  let e : Register J ≃ (Fin 2 × J × Bool × Bool × Bool) :=
    ⟨fun (a,b,c,j,q) => (q,j,c,b,a), fun (q,j,c,b,a) => (a,b,c,j,q),
      fun _ => rfl, fun _ => rfl⟩
  ext i k
  let f := fun p : Fin 2 × J × Bool × Bool × Bool =>
    X (p.2.2.2.2,p.2.2.2.1,p.2.2.1,p.2.1,i,p.1)
      (p.2.2.2.2,p.2.2.2.1,p.2.2.1,p.2.1,k,p.1)
  change (∑ j : Register J, f (e j)) = _
  rw [Equiv.sum_comp]
  simp only [f,Fintype.sum_prod_type,discard,Matrix.traceRight,Matrix.traceLeft,Matrix.of_apply]

/-- Immediate discard of a wired word gives its unconditional signal channel. -/
theorem wire_step (U : Pulse J D) (z : J) (B : Operator 2) (X : Operator D) :
    VariableBath.step (wired U) (localInput z B) X =
      channel (U * initial (I := Fin D × Fin 2) z) B X := by
  let e := (wire D J).symm
  let F := initial (I := Fin D × Fin 2) z
  have hw := congrArg (Matrix.reindex e e) (wire_input z B X)
  have hi : X ⊗ₖ localInput z B = Matrix.reindex e e (F * (X ⊗ₖ B) * Fᴴ) := by
    simpa [F,e,Matrix.reindex] using hw
  have hm (M N : Pulse J D) : Matrix.reindex e e (M * N) =
      Matrix.reindex e e M * Matrix.reindex e e N :=
    (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul M N
  unfold VariableBath.step
  rw [hi]
  change (Matrix.reindex e e U * _ * (Matrix.reindex e e U)ᴴ).traceRight = _
  rw [Matrix.conjTranspose_reindex, ← hm, ← hm]
  change (wired (U * (F * (X ⊗ₖ B) * Fᴴ) * Uᴴ)).traceRight = _
  rw [wire_discard]
  simp only [channel,F,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {L : Fin m → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
/-- Equality on a label-dependent local workspace, exposed for the bank type. -/
scoped instance registerEq (i : Fin m) : DecidableEq (Register (L i)) :=
  inferInstanceAs (DecidableEq (Bool × Bool × Bool × L i × Fin 2))


/-- Global ordered product with no intermediate discard, even of signal bits. -/
def deferred (U : ∀ i, Pulse (L i) D) (n : ℕ) :=
  VariableBath.program (fun i => Register (L i)) (fun i => wired (U i)) n

/-- The full product input for all bath, label and signal registers. -/
def inputs (z : ∀ i, L i) (B : Fin m → Operator 2) (n : ℕ) :=
  VariableBath.supply (fun i => Register (L i)) (fun i => localInput (z i) (B i)) n

/-- The same local words have exactly the same output with one final joint trace
as with immediate discard after each pulse. -/
theorem defer_all (U : ∀ i, Pulse (L i) D) (hu : ∀ i, U i ∈ Matrix.unitaryGroup _ ℂ)
    (z : ∀ i, L i) (B : Fin m → Operator 2) (hb : ∀ i, IsDensityOperator (B i)) (n : ℕ) :
    let W := deferred U n
    let Y := inputs z B n
    W ∈ Matrix.unitaryGroup _ ℂ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧
    ∀ X, (W * (X ⊗ₖ Y) * Wᴴ).traceRight =
      output (J := L) (fun i => U i * initial (I := Fin D × Fin 2) (z i)) B n X := by
  intro W Y
  obtain ⟨hw,hy,ht,hr⟩ := VariableBath.exact_program (A := fun i => Register (L i))
    (fun i => wired (U i)) (fun i => localInput (z i) (B i))
    (fun i => wired_unitary (hu i)) (fun i => local_density (z i) (hb i)) n
  refine ⟨hw,hy,ht,?_⟩
  intro X
  have he (i : Fin m) : VariableBath.step (wired (U i)) (localInput (z i) (B i)) =
      channel (U i * initial (I := Fin D × Fin 2) (z i)) (B i) :=
    funext (wire_step (U i) (z i) (B i))
  simpa only [he,output,W,Y,deferred,inputs] using hr X

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
