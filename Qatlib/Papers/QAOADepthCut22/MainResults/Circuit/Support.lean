/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cost
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Operator support and untouched wires

Commutation with both X and Z on each omitted site ensures the
matrix is diagonal and constant on those wires. This is a statement
about the full Heisenberg operator, for arbitrary input vectors,
as used on p. 8 of arXiv:2110.14206v3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}
    {S T' : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}

/-- A register operator commutes with the Pauli generators outside
the designated set of sites. -/
def ActsOn (S : Finset V) (A : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∀ v ∉ S, Commute (bitX v) A ∧ Commute (bitZ v) A

omit [DecidableEq V] in
theorem bitZ_hermitian (v : V) : (bitZ v)ᴴ = bitZ v := by
  rw [bitZ,Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp

theorem diagonal_comm (x y : (V → Bool) → ℂ) :
    Commute (diagonal x) (diagonal y) := by
  change diagonal x * diagonal y = diagonal y * diagonal x
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext
  exact mul_comm _ _

theorem xz_comm (h : u ≠ v) : Commute (bitX u) (bitZ v) := by
  change bitX u * bitZ v = bitZ v * bitX u
  ext x y
  rw [bitZ, Matrix.diagonal_mul,Matrix.mul_diagonal,bitX,Matrix.of_apply]
  split
  · next he =>
      subst y
      simp [toggle,Ne.symm h]
  · simp

namespace ActsOn

theorem mono (h : ActsOn S A) (hst : S ⊆ T') : ActsOn T' A :=
  fun _ hn => h _ (fun hs => hn (hst hs))

theorem mul (ha : ActsOn S A) (hb : ActsOn S B) : ActsOn S (A * B) :=
  fun i hi => ⟨(ha i hi).1.mul_right (hb i hi).1,(ha i hi).2.mul_right (hb i hi).2⟩

theorem adjoint (ha : ActsOn S A) : ActsOn S Aᴴ := by
  intro i hi
  obtain ⟨hx,hz⟩ := ha i hi
  constructor
  · change bitX i * Aᴴ = Aᴴ * bitX i
    simpa only [Matrix.conjTranspose_mul,bitX_hermitian] using!
      congrArg Matrix.conjTranspose hx.eq.symm
  · change bitZ i * Aᴴ = Aᴴ * bitZ i
    simpa only [Matrix.conjTranspose_mul,bitZ_hermitian] using!
      congrArg Matrix.conjTranspose hz.eq.symm

theorem evolution (ha : ActsOn S A) (t : ℝ) : ActsOn S (evolve t A) := by
  intro i hi
  obtain ⟨hx,hz⟩ := ha i hi
  exact ⟨((hx.smul_right Complex.I).smul_right (-t)).exp_right,
    ((hz.smul_right Complex.I).smul_right (-t)).exp_right⟩

theorem on_x (h : u ∈ S) : ActsOn S (bitX u) :=
  fun v hv => ⟨bitX_comm _ _,(xz_comm (fun he : u = v => hv (he ▸ h))).symm⟩

theorem on_z (h : u ∈ S) : ActsOn S (bitZ u) :=
  fun v hv => ⟨xz_comm (fun he : v = u => hv (he ▸ h)),diagonal_comm _ _⟩

/-- An operator with support `S` cannot change any outside bit. -/
theorem off_diagonal (h : ActsOn S A) (hv : v ∉ S) {x y : V → Bool} (he : x v ≠ y v) :
    A x y = 0 := by
  have hz := congrArg (fun M : Matrix (V → Bool) (V → Bool) ℂ => M x y) (h v hv).2.eq
  simp only [bitZ,Matrix.diagonal_mul,Matrix.mul_diagonal] at hz
  cases hx : x v <;> cases hy : y v <;> simp [hx,hy,Hyper.spin] at he hz
  · linear_combination hz / 2
  · linear_combination -hz / 2

/-- The matrix elements are independent of the common value of an
untouched bit. -/
theorem toggle_invariant (h : ActsOn S A) (hv : v ∉ S) (x y : V → Bool) :
    A (toggle v x) (toggle v y) = A x y := by
  have hx := congrArg (fun M : Matrix (V → Bool) (V → Bool) ℂ => M x (toggle v y)) (h v hv).1.eq
  have he (z) : toggle v z = toggle v y ↔ z = y :=
    (Function.Involutive.injective (toggle_twice v)).eq_iff
  simpa [bitX,Matrix.mul_apply,he] using! hx

end ActsOn

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
