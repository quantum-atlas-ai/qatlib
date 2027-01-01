/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.BitOracle

@[expose] public section

/-!
# Compiling a routed layer to two standard queries

For the model in [HoyerMoscaDeWolf2003, p. 3] we implement each
routed step by computing a bit, using it, and erasing it. This
constant factor is paid once after flattening the tree.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath

variable {L R : Type} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]

private theorem perm_mul (f g : R → R) :
    permMatrix f * permMatrix g = permMatrix (f ∘ g) := by
  ext r z
  rw [Matrix.mul_apply, Finset.sum_eq_single (g z)]
  · simp [permMatrix]
  · intro s _ hs
    simp [permMatrix, hs]
  simp

namespace Layer

variable (B : Layer L R) (i₀ : L)

/-- Swap the blank address with the selected leaf, preserving all other data. -/
def route (z : R × L × Bool) : R × L × Bool :=
  (z.1, Equiv.swap i₀ (B.addr z.1) z.2.1, z.2.2)

/-- Use the response bit to control the selected involution. -/
def respond (z : R × L × Bool) : R × L × Bool :=
  (if z.2.2 then B.flip z.1 else z.1, z.2)

omit [Fintype L] [Fintype R] [DecidableEq R] in
/-- Address preparation can be undone with the same gate. -/
theorem route_involutive : Function.Involutive (B.route i₀) := by
  rintro ⟨r,i,b⟩
  simp [route]

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- The controlled operation is reversible independently of the input. -/
theorem respond_involutive : Function.Involutive B.respond := by
  rintro ⟨r,i,b⟩
  cases b <;> simp [respond, B.inv r]

/-- The five operations of one routed layer, of which exactly two are queries. -/
def block (x : L → Bool) : Gate (R × L × Bool) :=
  permMatrix (B.route i₀) * oracle x * permMatrix B.respond * oracle x * permMatrix (B.route i₀)

/-- The compiled layer is an actual two-query word. -/
theorem block_queries : Queries L R 2 (B.block i₀) := by
  have h : Queries L R 0 (fun _ => permMatrix (B.route i₀)) :=
    .free _ (permMatrix_unitary (B.route_involutive i₀))
  have g : Queries L R 0 (fun _ => permMatrix B.respond) :=
    .free _ (permMatrix_unitary B.respond_involutive)
  exact ((((h.mul .read).mul g).mul .read).mul h)

omit [Fintype R] [Fintype L] [DecidableEq R] in
/-- Starting with clean scratch, reading the second time erases the response
since the data involution keeps the same address. -/
theorem block_action (x : L → Bool) (r : R) :
    B.route i₀ (bitQuery x (B.respond (bitQuery x (B.route i₀ (r,i₀,false))))) =
      (B.act x r, i₀, false) := by
  cases h : x (B.addr r) <;> simp [route, bitQuery, respond, act, B.stable, h]

/-- On the whole clean subspace, the compiled operator agrees with
the routed gate, including relative phases. -/
theorem block_clean (x : L → Bool) : Clean i₀ (B.gate x) (B.block i₀ x) := by
  intro r z a
  simp only [block, oracle, perm_mul]
  simp only [gate, permMatrix, Matrix.of_apply, Function.comp_apply,
    B.block_action i₀ x z]
  by_cases ha : a = (i₀,false) <;> simp [ha]

end Layer

/-- Compile an arbitrary routed algorithm to an ordinary XOR-query word
on one additional clean address-response pair. -/
theorem Routes.compile {q : ℕ} {U : (L → Bool) → Gate R} (h : Routes q U) (i₀ : L) :
    ∃ D, Queries L R (2*q) D ∧ ∀ x, Clean i₀ (U x) (D x) := by
  induction q generalizing U with
  | zero =>
    obtain ⟨A, ha, he⟩ := h
    rw [mul_zero]
    refine ⟨fun _ => TensorGate A (1 : Gate (L × Bool)),
      .free _ (tensorGate_unitary ha (unitaryGroup _ ℂ).one_mem), fun x => ?_⟩
    rw [he]
    exact Clean.lift _ _
  | succ n ih =>
    obtain ⟨A, B, E, ha, hE, he⟩ := h
    obtain ⟨D, hq, hc⟩ := ih hE
    have hk : Queries L R 0 (fun _ => TensorGate A (1 : Gate (L × Bool))) :=
      .free _ (tensorGate_unitary ha (unitaryGroup _ ℂ).one_mem)
    have hw := (hk.mul (B.block_queries i₀)).mul hq
    rw [show 2 * (n+1) = 0 + 2 + 2*n by omega]
    refine ⟨_, hw, fun x => ?_⟩
    rw [he]
    exact ((Clean.lift i₀ A).mul (B.block_clean i₀ x)).mul (hc x)

end Qatlib.Papers.BndErrSearch03.MainResults.Search
