/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The extended binary simplex code

The coordinate columns of the generator are all binary vectors, including the zero column
used in [BargZhou1998], §2. Evaluation of a linear form is injective, and the dual code
is the kernel of multiplication by the generator. Translation by a vector on which a
nonzero linear form takes value one proves character cancellation and the common distance
between distinct codewords.

[Author copy](https://user.eng.umd.edu/~abarg/reprints/rm1dq.pdf)
-/

namespace Qatlib.Papers.SimplexDec98.MainResults

open scoped BigOperators

/-- The binary field used for vector coordinates and code symbols. -/
abbrev Bit := ZMod 2

/-- Both the message dual space and the column indexing space use binary coordinates. -/
abbrev BinaryVector (m : ℕ) := Fin m → Bit

/-- An extended simplex word has one symbol at every binary vector. -/
abbrev Word (m : ℕ) := BinaryVector m → Bit

/-- The standard binary bilinear pairing on coordinate vectors. -/
def dot {m : ℕ} (u v : BinaryVector m) : Bit := ∑ i, u i * v i

/-- The extended simplex generator matrix assigns its column index to that column. -/
def generator (m : ℕ) : Matrix (Fin m) (BinaryVector m) Bit := fun i v => v i

/-- The codeword of a message is its evaluation on every generator column. -/
def encode {m : ℕ} (u : BinaryVector m) : Word m := dot u

/-- The dual parity check sums the columns selected by a word. -/
def syndrome {m : ℕ} (r : Word m) : BinaryVector m := fun i => ∑ v, r v * generator m i v

/-- A vector with a single one in coordinate `i`. -/
def basisVector {m : ℕ} (i : Fin m) : BinaryVector m := Pi.single i 1

/-- Encoding is multiplication of the message row by the generator matrix. -/
theorem encode_eq_vec_mul {m : ℕ} (u : BinaryVector m) :
    Matrix.vecMul u (generator m) = encode u := rfl

/-- The syndrome is multiplication of the generator by the word column. -/
theorem syndrome_eq_mul_vec {m : ℕ} (r : Word m) :
    Matrix.mulVec (generator m) r = syndrome r := by
  funext i
  simp only [Matrix.mulVec, dotProduct, generator, syndrome, mul_comm]

/-- Pairing with a standard coordinate vector reads that coordinate. -/
theorem dot_basis_right {m : ℕ} (u : BinaryVector m) (i : Fin m) :
    dot u (basisVector i) = u i := by
  simp [dot, basisVector, Pi.single_apply, mul_ite]

/-- The binary coordinate pairing is symmetric. -/
theorem dot_comm {m : ℕ} (u v : BinaryVector m) : dot u v = dot v u := by
  simp only [dot, mul_comm]

/-- Pairing is additive in the first argument. -/
theorem dot_add_left {m : ℕ} (u v x : BinaryVector m) :
    dot (u + v) x = dot u x + dot v x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Pairing is additive in the second argument. -/
theorem dot_add_right {m : ℕ} (u x y : BinaryVector m) :
    dot u (x + y) = dot u x + dot u y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The added zero column gives symbol zero for every codeword. -/
theorem encode_zero_column {m : ℕ} (u : BinaryVector m) : encode u 0 = 0 := by
  simp [encode, dot]

/-- Every message coordinate can be recovered from its standard basis column. -/
theorem encode_injective (m : ℕ) : Function.Injective (encode (m := m)) := by
  intro u v h
  funext i
  simpa only [encode, dot_basis_right] using congrFun h (basisVector i)

/-- Inner product with a codeword factors through the column parity checks. -/
theorem word_pairing_eq_dot_syndrome {m : ℕ} (u : BinaryVector m) (r : Word m) :
    (∑ v, r v * encode u v) = dot u (syndrome r) := by
  simp only [encode, dot, syndrome, generator, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring

/-- A word is orthogonal to every simplex codeword exactly when all generator
parity checks vanish. -/
theorem dual_iff_syndrome_zero {m : ℕ} (r : Word m) :
    (∀ u : BinaryVector m, ∑ v, r v * encode u v = 0) ↔ syndrome r = 0 := by
  simp only [word_pairing_eq_dot_syndrome]
  refine ⟨fun h => ?_, fun h u => by simp [h, dot]⟩
  funext i
  simpa [dot_comm (basisVector i), dot_basis_right] using h (basisVector i)

/-- Interpret a binary symbol as a Walsh phase. -/
noncomputable def bitSign (b : Bit) : ℝ := if b = 0 then 1 else -1

/-- The binary field has exactly the two named symbols. -/
private theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  have hb := ZMod.val_lt b
  have h : b.val = 0 ∨ b.val = 1 := by omega
  rcases h with h | h
  · exact Or.inl (ZMod.val_injective 2 (h.trans (show (0 : Bit).val = 0 by decide).symm))
  · exact Or.inr (ZMod.val_injective 2 (h.trans (show (1 : Bit).val = 1 by decide).symm))

/-- Every binary symbol is its own additive inverse. -/
theorem bit_add_self (b : Bit) : b + b = 0 := by
  rcases bit_cases b with rfl | rfl
  · rfl
  · decide

/-- Addition of binary symbols corresponds to multiplication of phases. -/
theorem bit_sign_add (a b : Bit) : bitSign (a + b) = bitSign a * bitSign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [bitSign, bit_add_self]

/-- A phase has absolute value one. -/
theorem abs_bit_sign (b : Bit) : |bitSign b| = 1 := by
  unfold bitSign
  split <;> norm_num

/-- The phases of the sums of two symbols indicate coordinate agreement. -/
theorem bit_sign_compare (a b : Bit) : bitSign (a + b) = if a ≠ b then -1 else 1 := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [bitSign, bit_add_self]

/-- Nonzero linear characters cancel over the entire binary cube. -/
theorem sum_character {m : ℕ} (u : BinaryVector m) :
    (∑ v : BinaryVector m, bitSign (dot u v)) =
      if u = 0 then (Fintype.card (BinaryVector m) : ℝ) else 0 := by
  classical
  by_cases hu : u = 0
  · simp [hu, dot, bitSign, nsmul_eq_mul]
  · have hcoord : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    obtain ⟨i, hi⟩ := hcoord
    have hshift : dot u (basisVector i) = 1 :=
      (dot_basis_right u i).trans ((bit_cases (u i)).resolve_left hi)
    have hsign : bitSign (1 : Bit) = -1 := by simp [bitSign]
    have hsum : (∑ v : BinaryVector m, bitSign (dot u v)) =
        -(∑ v : BinaryVector m, bitSign (dot u v)) := by
      calc
        _ = ∑ v : BinaryVector m, bitSign (dot u (v + basisVector i)) :=
          (Fintype.sum_equiv (Equiv.addRight (basisVector i)) _ _ (fun _ => rfl)).symm
        _ = _ := by
          simp only [dot_add_right, hshift, bit_sign_add, hsign, mul_neg, mul_one,
            Finset.sum_neg_distrib]
    rw [ite_eq_right hu]
    linarith

/-- The pairing characters have orthogonal rows. -/
theorem walsh_row_orthogonal {m : ℕ} (u w : BinaryVector m) :
    (∑ v : BinaryVector m, bitSign (dot u v) * bitSign (dot w v)) =
      if u = w then (Fintype.card (BinaryVector m) : ℝ) else 0 := by
  classical
  have hcancel : u + w = 0 ↔ u = w := by
    constructor <;> intro h <;> funext i
    · have hi : u i + w i = 0 := congrFun h i
      rcases bit_cases (u i) with hu | hu <;> rcases bit_cases (w i) with hw | hw <;>
        simp_all
    · have hi := congrFun h i
      change u i + w i = 0
      rw [hi]
      exact bit_add_self _
  simp only [← bit_sign_add, ← dot_add_left, sum_character, hcancel]

/-- The unnormalized Walsh correlation is length minus twice the Hamming distance. -/
theorem sum_sign_eq_hamming {I : Type*} [Fintype I] (r c : I → Bit) :
    (∑ v : I, bitSign (r v) * bitSign (c v)) =
      (Fintype.card I : ℝ) - 2 * hammingDist r c := by
  classical
  have hpoint (v : I) :
      bitSign (r v) * bitSign (c v) = 1 - 2 * (if r v ≠ c v then (1 : ℝ) else 0) := by
    rw [← bit_sign_add, bit_sign_compare]
    split_ifs <;> norm_num
  simp only [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  congr 2
  simp [hammingDist, Finset.sum_ite]

/-- Distinct messages give codewords at exactly half the block length. -/
theorem twice_codeword_distance {m : ℕ} {u v : BinaryVector m} (h : u ≠ v) :
    2 * hammingDist (encode u) (encode v) = Fintype.card (BinaryVector m) := by
  have he := sum_sign_eq_hamming (encode u) (encode v)
  rw [show (∑ x, bitSign (encode u x) * bitSign (encode v x)) = 0 from by
    simpa [encode, h] using walsh_row_orthogonal u v] at he
  exact_mod_cast (show (2 : ℝ) * hammingDist (encode u) (encode v) =
    Fintype.card (BinaryVector m) by linarith)

end Qatlib.Papers.SimplexDec98.MainResults
