/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Classical input and the quantum registers of a discriminative Boltzmann machine

Section III.B, Eqs. (45)–(47), of [Amin et al.](https://arxiv.org/abs/1601.02036v1)
clamps a real classical feature vector in both phases. The input couplings become
one-site Z biases. Fixing the output in the positive-phase compression also
removes matrix entries that flip an output bit.
-/

@[expose] public section
noncomputable section
namespace Qatlib.Papers.QBoltzmann16.ClampedRegister

variable {m o h : ℕ}

/-- The quantum sites consist of the output and hidden spins. -/
abbrev Site (o h : ℕ) := Fin o ⊕ Fin h

/-- Eigenvalue of Z on a computational-basis bit. -/
def spin (b : Bool) : ℝ := if b then -1 else 1

/-- Classical feature-dependent bias in Eq. (46). -/
def bias (b : Site o h → ℝ) (w : Site o h → Fin m → ℝ) (x : Fin m → ℝ)
    (i : Site o h) : ℝ := b i + ∑ j, w i j * x j

/-- Transverse flips and longitudinal fields and interactions of Eq. (45). -/
def hamiltonian (gamma b : Site o h → ℝ) (w : Site o h → Fin m → ℝ)
    (J : Site o h → Site o h → ℝ) (x : Fin m → ℝ) :
    Matrix (Site o h → Bool) (Site o h → Bool) ℝ :=
  Matrix.of fun s t =>
    -(∑ i, if s = Function.update t i (!(t i)) then gamma i else 0) -
    (if s = t then (∑ i, bias b w x i * spin (s i)) +
      ∑ i, ∑ j, J i j * spin (s i) * spin (s j) else 0)

/-- Changing the classical feature vector changes only the diagonal field on existing sites. -/
theorem feature_difference (gamma b : Site o h → ℝ) (w : Site o h → Fin m → ℝ)
    (J : Site o h → Site o h → ℝ) (x x' : Fin m → ℝ) (s t : Site o h → Bool) :
    hamiltonian gamma b w J x s t - hamiltonian gamma b w J x' s t =
      if s = t then -(∑ i, (∑ j, w i j * (x j - x' j)) * spin (s i)) else 0 := by
  by_cases he : s = t
  · subst t
    simp only [hamiltonian, Matrix.of_apply, ite_true, bias]
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_sub_distrib]
    ring
  · simp [hamiltonian, he]

/-- For a fixed output string the compressed Hamiltonian acts on hidden strings alone. -/
def positiveBlock (H : Matrix (Site o h → Bool) (Site o h → Bool) ℝ)
    (y : Fin o → Bool) : Matrix (Fin h → Bool) (Fin h → Bool) ℝ :=
  H.submatrix (Sum.elim y ·) (Sum.elim y ·)

/-- An output flip has no matrix entry inside the fixed-output sector. -/
theorem output_flip_excluded (y : Fin o → Bool) (s t : Fin h → Bool) (i : Fin o) :
    Sum.elim y s ≠ Function.update (Sum.elim y t) (.inl i) (!(y i)) := by
  intro he
  have hb := congrFun he (.inl i)
  simp at hb

/-- Clamping the output preserves the bias law on the hidden register. -/
theorem positive_feature_difference (gamma b : Site o h → ℝ) (w : Site o h → Fin m → ℝ)
    (J : Site o h → Site o h → ℝ) (x x' : Fin m → ℝ) (y : Fin o → Bool)
    (s : Fin h → Bool) :
    positiveBlock (hamiltonian gamma b w J x) y s s -
      positiveBlock (hamiltonian gamma b w J x') y s s =
      -(∑ i, (∑ j, w i j * (x j - x' j)) * spin (Sum.elim y s i)) := by
  simpa [positiveBlock] using feature_difference gamma b w J x x' (Sum.elim y s) (Sum.elim y s)

/-- The full conditional operator has o+h qubits, and its clamped output block
has h qubits. Neither register's dimension depends on the classical input length. -/
theorem phase_register_dimensions (o h : ℕ) :
    Fintype.card (Site o h → Bool) = 2 ^ (o + h) ∧
      Fintype.card (Fin h → Bool) = 2 ^ h := by simp [Site]

end Qatlib.Papers.QBoltzmann16.ClampedRegister
