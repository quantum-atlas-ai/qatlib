/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Central
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two oscillator pairs from the canonical commutation relations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


/-- A commuting family supplies the zero central matrix. -/
theorem central_self (hx : ∀ i j, ad (x i) (x j) = 0) : Central x x 0 := by
  intro i j
  simp [hx]

/-- The opposite mixed canonical bracket. -/
theorem Canonical.px (h : Canonical x p) : Central p x (-Complex.I) := by
  intro i j
  rw [reverse_ad,h.xp]
  by_cases hij : i = j <;> simp [hij,Ne.symm]

/-- A diagonal position shear sends each momentum to its own
coordinate under one bracket. -/
theorem Canonical.diagonal_xp (h : Canonical x p) (i : Fin M) :
    ad (diagonalPart x) (p i) = x i := by
  rw [Central.diagonal h.xp,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

/-- A diagonal momentum shear gives the opposite infinitesimal
action on each position coordinate. -/
theorem Canonical.diagonal_px (h : Canonical x p) (i : Fin M) :
    ad (diagonalPart p) (x i) = -p i := by
  rw [h.px.diagonal,neg_mul_neg,Complex.I_mul_I,neg_one_smul]

/-- A diagonal shear fixes each coordinate of the same kind. -/
theorem diagonal_fixed (hx : ∀ i j, ad (x i) (x j) = 0) (i : Fin M) :
    ad (diagonalPart x) (x i) = 0 := by
  rw [(central_self hx).diagonal,mul_zero,zero_smul]

/-- A collective shear fixes the sum of its defining coordinates. -/
theorem center_fixed (hx : ∀ i j, ad (x i) (x j) = 0) (hm : 0 < M) :
    ad (collective x) (∑ i, x i) = 0 := by
  rw [(central_self hx).center_sum hm,mul_zero,zero_smul]

/-- Acting twice on a coordinate square transports both factors
to the conjugate coordinate. -/
theorem double_square {X A B : Operator D} (h : ad X A = B) (hz : ad X B = 0) :
    ad X (ad X (square A)) = (2:ℝ) • square B := by
  rw [square,right_scalar,derivation,h,right_scalar,map_add,derivation,derivation,
    h,hz,zero_mul,mul_zero,zero_add,add_zero,smul_add,two_smul,square]

/-- Squaring removes a sign in the first-order transport. -/
theorem square_neg (A : Operator D) : square (-A) = square A := by
  rw [square,neg_mul_neg,square]

/-- The two diagonal quadratic sums obey the oscillator relations. -/
theorem Canonical.diagonal_pair (h : Canonical x p) :
    Oscillator (diagonalPart x) (diagonalPart p) := by
  constructor
  · have hh (i) := double_square (h.diagonal_xp i) (diagonal_fixed h.xx i)
    change ad (diagonalPart x) (ad (diagonalPart x) (∑ i, square (p i))) = _
    rw [map_sum,map_sum,Finset.sum_congr rfl (fun i _ => hh i),← Finset.smul_sum]
    rfl
  have hh (i) := double_square (h.diagonal_px i) (by rw [map_neg,diagonal_fixed h.pp,neg_zero])
  rw [reverse_ad (diagonalPart x),map_neg,neg_smul]
  change -(ad (diagonalPart p) (ad (diagonalPart p) (∑ i, square (x i)))) = _
  rw [map_sum,map_sum,Finset.sum_congr rfl (fun i _ => hh i)]
  simp only [square_neg,Finset.smul_sum,diagonalPart]

/-- The normalized collective pair has the same frequency-one
commutator relations, with no residual M factor. -/
theorem Canonical.collective_pair (h : Canonical x p) (hm : 0 < M) :
    Oscillator (collective x) (collective p) := by
  have ht : ad (collective x) (∑ i, p i) = ∑ i, x i := by
    rw [Central.center_sum h.xp hm,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  have hu : ad (collective p) (∑ i, x i) = -(∑ i, p i) := by
    rw [h.px.center_sum hm,neg_mul_neg,Complex.I_mul_I,neg_one_smul]
  constructor
  · have he := double_square ht (center_fixed h.xx hm)
    unfold collective at he ⊢
    rw [map_smul,map_smul,he,smul_comm (M:ℝ)⁻¹]
  have he := double_square hu (by rw [map_neg,center_fixed h.pp hm,neg_zero])
  rw [reverse_ad (collective x),map_neg,neg_smul]
  unfold collective at he ⊢
  rw [map_smul,map_smul,he,square_neg,smul_comm (M:ℝ)⁻¹]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
