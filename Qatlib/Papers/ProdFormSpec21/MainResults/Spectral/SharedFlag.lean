/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WeightedReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coherent distribution of the phase query flag to clean work bits
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}


/-- The extra Boolean controls used in a parallel pulse round. -/
abbrev WorkBits (w : ℕ) := Fin w → Bool

/-- The old query register, consisting of Fourier label,
single threshold flag and data. -/
abbrev PhaseData (m D : ℕ) := Fin m × Bool × Fin D

/-- The same data augmented by w initially clean controls. -/
abbrev ParallelData (w m D : ℕ) := WorkBits w × PhaseData m D

/-- Computational-basis work string containing one flag value
at the specified target sites and zero elsewhere. -/
def flagMask (S : Finset (Fin W₀)) (b : Bool) : WorkBits W₀ :=
  fun j => if j ∈ S then b else false

/-- Coherent encoding of an arbitrary phase-register state,
correlating selected work bits with the original threshold flag. -/
def encodeFlag (S : Finset (Fin W₀)) (v : QState (PhaseData m D)) :
    QState (ParallelData W₀ m D) :=
  fun z => if z.1 = flagMask S z.2.2.1 then v z.2 else 0

/-- With no selected controls this is the ordinary zero-ancilla
input embedding. -/
theorem encode_empty (w : ℕ) (v : QState (PhaseData m D)) :
    encodeFlag (∅ : Finset (Fin w)) v = TensorState (Ket (fun _ => false)) v := by
  funext z
  have he (b : Bool) : flagMask (∅ : Finset (Fin w)) b = fun _ => false := by
    funext j
    simp [flagMask]
  simp [encodeFlag,TensorState,Qatlib.Foundations.PureStateMath.Ket,he,ite_mul]

/-- XOR the common control bit into one specified work bit. -/
def flipTarget (j : Fin W₀) (b : Bool) (a : WorkBits W₀) : WorkBits W₀ :=
  fun k => if k = j then b ^^ a k else a k

/-- XOR twice restores the complete control string. -/
theorem flip_involutive (j : Fin W₀) (b : Bool) : Function.Involutive (flipTarget j b) := by
  intro a
  funext k
  by_cases h : k = j
  · cases b <;> simp [flipTarget,h]
  simp [flipTarget,h]

/-- A CNOT onto a fresh bit extends the correlated mask by that bit. -/
theorem flip_mask {j : Fin W₀} {S : Finset (Fin W₀)} (hj : j ∉ S) (b : Bool) :
    flipTarget j b (flagMask S b) = flagMask (insert j S) b := by
  funext k
  by_cases h : k = j
  · simp [flipTarget,flagMask,h,hj]
  simp [flipTarget,flagMask,h]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
