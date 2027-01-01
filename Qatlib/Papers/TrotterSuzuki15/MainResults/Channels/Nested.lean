/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Intertwining every commutator before taking maxima
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}

/-- A global endomorphism and a local one agree on an entire
channel of algebraic tests. -/
def Acts (n : ℕ) (X : Module.End ℂ Domain) (A : Operator (Test (width n))) :=
  ∀ w, X (DFinsupp.single n w) = DFinsupp.single n (A w)

/-- The initial basis directions agree channel by channel. -/
theorem acts_basis (n : ℕ) (i : Fin 3) : Acts n (generator i) (basis (width n) i) :=
  stack_one _ n

/-- Commutation intertwines the restricted and full actions. -/
theorem Acts.bracket {A : Operator (Test (width n))} (h : Acts n X A) (i : Fin 3) :
    Acts n (generator i * X - X * generator i) (ad (basis (width n) i) A) := by
  intro w
  have hb := acts_basis n i
  unfold Acts at h hb
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,h,hb,hb,h,
    ← DFinsupp.single_sub]
  rfl

/-- The same transport holds for every nesting depth. -/
theorem Acts.fold {A : Operator (Test (width n))} (h : Acts n X A) (xs : List (Fin 2)) :
    Acts n (xs.foldl (fun Y i => generator i.castSucc * Y - Y * generator i.castSucc) X)
      (xs.foldl (fun F i => ad (basis (width n) i.castSucc) F) A) := by
  induction xs generalizing X A with
  | nil => exact h
  | cons i is ih => exact ih (h.bracket _)

/-- The right-nested commutator of the fixed generators.
The seed and every outer index range over the two active terms. -/
def nested (i : Fin 2) (xs : List (Fin 2)) :=
  xs.foldl (fun Y j => generator j.castSucc * Y - Y * generator j.castSucc)
    (generator i.castSucc)

/-- Every actual commutator measurement agrees with its
one-channel counterpart at every time. -/
theorem nested_norm (i : Fin 2) (xs : List (Fin 2)) (n : ℕ) (s : ℝ) :
    ‖embed (nested i xs (path n s))‖ =
    ‖nestedOp (width n) i xs (orbit (initial (pos n) (small n)) s)‖ := by
  have ha : Acts n (nested i xs) (nestedOp (width n) i xs) :=
    (acts_basis _ _).fold xs
  unfold Acts at ha
  rw [path,ha,embed_one,channel_norm]
  exact UniformSpace.Completion.norm_coe _

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
