/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Evolution
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The independent-set register of Section VII

The basis labels are precisely the legal Boolean strings. The
walk Hamiltonian retains the one-bit moves between these strings.
The cost counts occupied vertices.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit (evolve)

variable {V : Type} (G : SimpleGraph V)

/-- A legal string in Eq. (37), with a proof that no edge has both endpoints selected. -/
@[ext] structure Legal where
  /-- Occupation bit at each vertex. -/
  bits : V → Bool
  /-- Adjacent vertices cannot both be occupied. -/
  valid : ∀ u v, G.Adj u v → bits u = true → bits v = false

/-- The all-zero string belongs to the restricted register for every graph. -/
def empty : Legal G := ⟨fun _ => false,by simp⟩

instance : Nonempty (Legal G) := ⟨empty G⟩

variable [Fintype V]

instance : Fintype (Legal G) := by
  classical
  exact Fintype.ofInjective Legal.bits (fun _ _ h => Legal.ext h)

instance : DecidableEq (Legal G) :=
  fun x y => decidable_of_iff (x.bits = y.bits) ⟨Legal.ext,congrArg Legal.bits⟩

/-- The support of the bit string. -/
def support (x : Legal G) := Finset.univ.filter fun v => x.bits v = true

/-- Equation (37), in the real units used for expected scores. -/
def cost (x : Legal G) : ℝ := (support G x).card

/-- The actual size of the selected set is a sum of occupation indicators. -/
theorem cost_eq (x : Legal G) :
    cost G x = ∑ v, if x.bits v then (1:ℝ) else 0 := by
  simp [cost,support,Finset.sum_boole]

/-- The measurement range lies between zero and the vertex count. -/
theorem cost_range (x : Legal G) : cost G x ∈ Set.Icc (0:ℝ) (Fintype.card V) :=
  ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩

/-- Only the empty independent set has cost zero. -/
theorem cost_zero_iff (x : Legal G) : cost G x = 0 ↔ x = empty G := by
  constructor
  · intro h
    have he : support G x = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h)
    apply Legal.ext
    funext v
    have hn : v ∉ support G x := by simp [he]
    simpa [support,empty] using hn
  · rintro rfl
    simp [cost,support,empty]

/-- The cost operator in Eq. (38). -/
def driver : Matrix (Legal G) (Legal G) ℂ := diagonal fun x => (cost G x : ℂ)

/-- The cost operator is self-adjoint. -/
theorem driver_hermitian : (driver G)ᴴ = driver G := by
  rw [driver,diagonal_conjTranspose]
  congr 1
  funext x
  simp

/-- The phase of each legal configuration under Eq. (38). -/
theorem evolve_driver (γ : ℝ) :
    evolve γ (driver G) =
      diagonal (fun x => Complex.exp (-Complex.I * (γ:ℂ) * (cost G x:ℂ))) := by
  rw [evolve,driver,← diagonal_smul,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,
    Complex.ofReal_neg,← Complex.exp_eq_exp_ℂ]
  congr 1
  ring

/-- The number of positions at which the two legal strings differ. -/
def distance (x y : Legal G) := (Finset.univ.filter fun v => x.bits v ≠ y.bits v).card

/-- Equation (39), the hypercube adjacency matrix restricted to legal strings. -/
def mixer : Matrix (Legal G) (Legal G) ℂ :=
  Matrix.of fun x y => if distance G x y = 1 then 1 else 0

/-- Reversing a legal one-bit move gives another legal move. -/
theorem distance_comm (x y : Legal G) : distance G x y = distance G y x := by
  unfold distance
  congr 1
  ext v
  simp [ne_comm]

/-- The restricted hypercube adjacency operator is self-adjoint. -/
theorem mixer_hermitian : (mixer G)ᴴ = mixer G := by
  ext x y
  simp [mixer,conjTranspose_apply,distance_comm G y x]

end Qatlib.Papers.QAOAOrig14.MainResults.Independent
