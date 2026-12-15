/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GraphCut20.CutQuery
public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.BinaryShift
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.CharacterQFT
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor

/-!
# Coherent cut queries and exact Fourier readout

[GraphCut20], Lemmas 9, 11 and 21. An answer-register translation gives a phase
query when its target is prepared in a character state. Composing the weighted
bit-plane queries of Lemma 9 and applying the product Fourier transform recovers
the entire modular vector. A graph cut is a special case of the value register.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.GraphCut20.CoherentCuts

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TensorRegisters.RegisterModel.BinaryShift
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Papers.GraphCut20

/-- Write one query answer by translation, retaining the query address. -/
def addAnswer {X G : Type*} [AddGroup G] (f : X → G) : Equiv.Perm (X × G) where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The paper's graph cut-register operation realizes a unitary. -/
theorem cut_unitary {V : Type*} [Fintype V] [DecidableEq V]
    (bits : ℕ) (w : V → V → ℕ) :
    permU (cutOracle bits w) ∈ Matrix.unitaryGroup (Finset V × ZMod (2 ^ bits)) ℂ :=
  permU_unitary _

/-- The normalized auxiliary Fourier mode prepared in Lemma 9. -/
def answerMode (M : ℕ) [NeZero M] : QState (ZMod M) :=
  fun a => characterScale M 1 * ZMod.stdAddChar a

/-- A single coherent answer addition kicks back the negative character, leaving the auxiliary
mode intact for the next query. -/
theorem add_answer_kickback {X : Type*} [Fintype X] [DecidableEq X]
    {M : ℕ} [NeZero M] (f : X → ZMod M) (ψ : QState X) :
    ApplyGate (permU (addAnswer f)) (TensorState ψ (answerMode M)) =
      TensorState (fun x => ZMod.stdAddChar (-f x) * ψ x) (answerMode M) := by
  ext ⟨x, a⟩
  change (permU (addAnswer f) *ᵥ TensorState ψ (answerMode M)) (x, a) = _
  rw [permU_mulVec]
  change ψ x * (characterScale M 1 * ZMod.stdAddChar (a - f x)) =
    (ZMod.stdAddChar (-f x) * ψ x) * (characterScale M 1 * ZMod.stdAddChar a)
  rw [sub_eq_add_neg, ZMod.stdAddChar.map_add_eq_mul]
  ring

/-- Coherently execute the input list of weighted bit-plane value queries in order. -/
def runQueries {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ} [NeZero M]
    (queries : List (X → ZMod M)) (ψ : QState (X × ZMod M)) : QState (X × ZMod M) :=
  queries.foldl (fun ψ f => ApplyGate (permU (addAnswer f)) ψ) ψ

/-- The actual query list encodes the sum of its weighted answers as a phase. -/
theorem query_list_kickback {X : Type*} [Fintype X] [DecidableEq X]
    {M : ℕ} [NeZero M] (qs : List (X → ZMod M)) (ψ : QState X) :
    runQueries qs (TensorState ψ (answerMode M)) =
      TensorState (fun x => ZMod.stdAddChar (-((qs.map fun f => f x).sum)) * ψ x)
        (answerMode M) := by
  induction qs generalizing ψ with
  | nil =>
      simp [runQueries]
  | cons f qs ih =>
      change runQueries qs (ApplyGate (permU (addAnswer f)) (TensorState ψ (answerMode M))) = _
      rw [add_answer_kickback, ih]
      congr 1
      funext x
      simp only [List.map_cons, List.sum_cons, neg_add, ZMod.stdAddChar.map_add_eq_mul]
      ring

/-- The Fourier gate maps the normalized negative-character state back to the corresponding
computational basis ket. -/
theorem fourier_character_readout {M : ℕ} [NeZero M] {k : ℕ}
    (v : Fin k → ZMod M) :
    characterQFT (fun t => characterScale M k * prodStdAddChar (-v) t) = Ket v := by
  ext y
  rw [characterQFT_apply]
  have h (t : Fin k → ZMod M) :
      prodStdAddChar y t * (characterScale M k * prodStdAddChar (-v) t) =
        characterScale M k * prodStdAddChar (y - v) t := by
    rw [sub_eq_add_neg, prodStdAddChar_add, AddChar.mul_apply]
    ring
  simp_rw [h, ← Finset.mul_sum, ← mul_assoc, sum_prodStdAddChar]
  by_cases he : y = v
  · subst y
    simp [Ket, characterScale_mul_self_mul_card]
  · simp [Ket, he, sub_ne_zero.mpr he]

/-- Perfect reconstruction in Lemma 9 once the bit-plane sums represent the modular inner
product. The same auxiliary register is untouched by the final Fourier gate. -/
theorem modular_vector_readout {M : ℕ} [NeZero M] {k : ℕ}
    (v : Fin k → ZMod M) (qs : List ((Fin k → ZMod M) → ZMod M))
    (hbits : ∀ t, (qs.map fun f => f t).sum = ∑ i, v i * t i) :
    ApplyGate (TensorGate (characterQFTGate (N := M) k) (1 : Matrix (ZMod M) (ZMod M) ℂ))
      (runQueries qs (TensorState (fun _ => characterScale M k) (answerMode M))) =
        TensorState (Ket v) (answerMode M) := by
  rw [query_list_kickback, applyGate_tensorGate, applyGate_one]
  have hfun : (fun t => ZMod.stdAddChar (-(qs.map fun f => f t).sum) * characterScale M k) =
      (fun t => characterScale M k * prodStdAddChar (-v) t) := by
    funext t
    rw [hbits, prodStdAddChar_apply, mul_comm (characterScale M k)]
    congr 1
    rw [← Finset.sum_neg_distrib]
    simp only [Pi.neg_apply, mul_neg, mul_comm (t _) (v _)]
    classical
    generalize hs : (Finset.univ : Finset (Fin k)) = S
    clear hs
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, ZMod.stdAddChar.map_add_eq_mul, ih]
  rw [hfun]
  congr 1
  rw [← fourier_character_readout v, characterQFT_eq_mulVec]
  rfl

/-- A graph cut query kicks back the crossed-edge value while retaining the answer mode. -/
theorem cut_phase_kickback {V : Type*} [Fintype V] [DecidableEq V]
    (bits : ℕ) (w : V → V → ℕ) (ψ : QState (Finset V)) :
    ApplyGate (permU (cutOracle bits w)) (TensorState ψ (answerMode (2 ^ bits))) =
      TensorState (fun S => ZMod.stdAddChar (-(cutWeight w S : ZMod (2 ^ bits))) * ψ S)
        (answerMode (2 ^ bits)) :=
  add_answer_kickback (fun S => (cutWeight w S : ZMod (2 ^ bits))) ψ

/-- Turn the weighted bit planes of the query register into the subset-sum query list of
Lemma 9. Each list entry passes a Boolean selector to the same vector of values. -/
def bitPlaneQueries {M k m : ℕ} (v : Fin k → ZMod M)
    (plane : Fin m → (Fin k → ZMod M) → Fin k → Bool) :
    List ((Fin k → ZMod M) → ZMod M) :=
  List.ofFn (fun j t => (2 : ZMod M) ^ j.val * ∑ i, if plane j t i then v i else 0)

/-- The bit-plane queries recover the entire modular vector using precisely one
query per digit plane. -/
theorem bit_plane_readout {M : ℕ} [NeZero M] {k m : ℕ} (v : Fin k → ZMod M)
    (plane : Fin m → (Fin k → ZMod M) → Fin k → Bool)
    (hdigits : ∀ t i, (∑ j, if plane j t i then (2 : ZMod M) ^ j.val else 0) = t i) :
    (bitPlaneQueries v plane).length = m ∧
    ApplyGate (TensorGate (characterQFTGate (N := M) k) (1 : Matrix (ZMod M) (ZMod M) ℂ))
      (runQueries (bitPlaneQueries v plane)
        (TensorState (fun _ => characterScale M k) (answerMode M))) =
        TensorState (Ket v) (answerMode M) := by
  refine ⟨by simp [bitPlaneQueries], ?_⟩
  apply modular_vector_readout
  intro t
  simp only [bitPlaneQueries, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hdigits t i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases plane j t i <;> simp [mul_comm]

/-- Lemma 15's OR readout is the nonzero test of the decoded row sum.
The fit inequality is the condition that prevents modular wraparound. -/
theorem row_or_from_mod {J : Type*} (M : ℕ) [NeZero M] (S : Finset J)
    (row : J → ℕ) (hfit : (∑ j ∈ S, row j) < M) :
    (↑(∑ j ∈ S, row j) : ZMod M).val ≠ 0 ↔ ∃ j ∈ S, row j ≠ 0 := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hfit]
  classical
  have hsum : (∑ j ∈ S, row j) = 0 ↔ ∀ j ∈ S, row j = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (row j))
  rw [ne_eq, hsum]
  push Not
  rfl

end Qatlib.Papers.GraphCut20.CoherentCuts
