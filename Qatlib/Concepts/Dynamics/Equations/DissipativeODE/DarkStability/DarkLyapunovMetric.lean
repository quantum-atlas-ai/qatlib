/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Equations.DissipativeODE.DarkStability.CayleyDissipation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Corrected Lyapunov metrics for finite dissipative generators

Two commutator identities determine the energy expansion in a quadratic
correction of a Lyapunov metric. For a pair of opposite skew generators,
a common positive metric cannot certify positive total decay rate on a
nonzero direction in the loss kernel.
-/

public section

set_option autoImplicit false

namespace Qatlib.Concepts.DissipativeODE.DarkStability

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two commutator equations cancel the first two orders of off-diagonal
loss in the energy identity. Here `K` is the skew Hamiltonian, `Z` is the
centered loss, and `D` is its block-diagonal compression at the same center. -/
theorem twice_corrected_energy_identity (K Z D X Y : Matrix ι ι ℂ)
    (hK : Kᴴ = -K) (hZ : Zᴴ = Z)
    (hX : X * K - K * X = (Z - D) + (Z - D))
    (hY : Y * K - K * Y = Z * X + X * Z) :
    (K - Z)ᴴ * (1 + X + Y) + (1 + X + Y) * (K - Z) =
      -(D + D) - (Z * Y + Y * Z) := by
  calc
    _ = (X * K - K * X) + (Y * K - K * Y) - (Z + Z) -
        (Z * X + X * Z) - (Z * Y + Y * Z) := by
      rw [Matrix.conjTranspose_sub, hK, hZ]
      noncomm_ring
    _ = _ := by
      rw [hX, hY]
      abel

/-- Positivity of the corrected metric and a semidefinite comparison of the
remaining weighted loss certify the spectrum of the actual centered generator. -/
theorem corrected_metric_spectrum_re_le (K Z D X Y : Matrix ι ι ℂ)
    (hK : Kᴴ = -K) (hZ : Zᴴ = Z)
    (hX : X * K - K * X = (Z - D) + (Z - D))
    (hY : Y * K - K * Y = Z * X + X * Z)
    (hP : (1 + X + Y).PosDef) (c : ℝ)
    (hLoss : (D + (1 / 2 : ℂ) • (Z * Y + Y * Z) - (c : ℂ) • (1 + X + Y)).PosSemidef) :
    ∀ z ∈ spectrum ℂ (K - Z), z.re ≤ -c := by
  refine spectrum_re_le_of_weighted_loss (K - Z) (1 + X + Y)
    (D + (1 / 2 : ℂ) • (Z * Y + Y * Z)) ?_ hP c hLoss
  rw [twice_corrected_energy_identity K Z D X Y hK hZ hX hY, smul_add, smul_smul]
  have hhalf : (-2 : ℂ) * (1 / 2 : ℂ) = -1 := by norm_num
  rw [hhalf, neg_one_smul, show (-2 : ℂ) = -(2 : ℂ) from rfl, neg_smul, two_smul]
  abel

/-- A skew perturbation and an added Hermitian loss change the weighted energy
by the unweighted added loss plus a residual depending only on the metric's
departure from the identity. -/
theorem structured_added_loss_energy (A P K D : Matrix ι ι ℂ)
    (hK : Kᴴ = -K) (hD : Dᴴ = D) :
    ((A + K - D)ᴴ * P + P * (A + K - D)) - (Aᴴ * P + P * A) =
      -(D + D) + ((P - 1) * K - K * (P - 1)) -
        ((P - 1) * D + D * (P - 1)) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hK, hD]
  noncomm_ring

/-- Reversing the Hamiltonian leaves the finite maximum dark space unchanged,
since every observation acquires only a nonzero scalar. -/
theorem darkSpace_neg_hamiltonian (H L : Matrix ι ι ℂ) :
    darkSpace (-H) L = darkSpace H L := by
  have hpower (k : ℕ) : (-H) ^ k = ((-1 : ℂ) ^ k) • H ^ k := by
    rw [← smul_pow, neg_one_smul]
  ext v
  simp only [mem_darkSpace_iff, hpower, Matrix.smul_mulVec, Matrix.mulVec_smul]
  constructor
  · intro h k hk
    exact (smul_eq_zero.mp (h k hk)).resolve_left (pow_ne_zero _ (by norm_num))
  · intro h k hk
    rw [h k hk, smul_zero]

/-- With a nonzero direction in the loss kernel, opposite skew generators
cannot both be certified with a positive average rate in one quadratic
metric. The two rates are allowed to differ. -/
theorem common_metric_rate_sum_nonpos (K L P : Matrix ι ι ℂ)
    (hK : Kᴴ = -K) (hL : Lᴴ = L) (hP : P.PosDef)
    (v : ι → ℂ) (hv : v ≠ 0) (hLv : L *ᵥ v = 0) (c₁ c₂ : ℝ)
    (hg₁ : (-((K - L)ᴴ * P + P * (K - L)) - ((2 * c₁ : ℝ) : ℂ) • P).PosSemidef)
    (hg₂ : (-((-K - L)ᴴ * P + P * (-K - L)) - ((2 * c₂ : ℝ) : ℂ) • P).PosSemidef) :
    c₁ + c₂ ≤ 0 := by
  let E₁ := (K - L)ᴴ * P + P * (K - L)
  let E₂ := (-K - L)ᴴ * P + P * (-K - L)
  let J := L * P + P * L
  have henergy : E₁ + E₂ = -(J + J) := by
    dsimp [E₁, E₂, J]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, hK, hL]
    noncomm_ring
  have hleft : star v ᵥ* L = 0 := by
    calc
      star v ᵥ* L = star v ᵥ* Lᴴ := by rw [hL]
      _ = star (L *ᵥ v) := by rw [Matrix.vecMul_conjTranspose, star_star]
      _ = 0 := by rw [hLv, star_zero]
  have hj : star v ⬝ᵥ (J *ᵥ v) = 0 := by
    simp [J, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hleft, hLv]
  let f (M : Matrix ι ι ℂ) := (star v ⬝ᵥ (M *ᵥ v)).re
  have hadd (A B : Matrix ι ι ℂ) : f (A + B) = f A + f B := by
    simp [f, Matrix.add_mulVec, dotProduct_add]
  have hneg (A : Matrix ι ι ℂ) : f (-A) = -f A := by
    simp [f, Matrix.neg_mulVec, dotProduct_neg]
  have hsub (A B : Matrix ι ι ℂ) : f (A - B) = f A - f B := by
    rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
  have hscale (r : ℝ) : f ((r : ℂ) • P) = r * f P := by
    simp [f, Matrix.smul_mulVec, dotProduct_smul, Complex.mul_re]
  have hPpos : 0 < f P := (RCLike.pos_iff.mp (hP.dotProduct_mulVec_pos hv)).1
  have hz : f J = 0 := by simp [f, hj]
  have hsum : f E₁ + f E₂ = 0 := by rw [← hadd, henergy, hneg, hadd, hz, add_zero, neg_zero]
  have hb₁ := hg₁.re_dotProduct_nonneg v
  have hb₂ := hg₂.re_dotProduct_nonneg v
  change 0 ≤ f (-E₁ - ((2 * c₁ : ℝ) : ℂ) • P) at hb₁
  change 0 ≤ f (-E₂ - ((2 * c₂ : ℝ) : ℂ) • P) at hb₂
  rw [hsub, hneg, hscale] at hb₁ hb₂
  apply le_of_not_gt
  intro hr
  have hpos := mul_pos hr hPpos
  nlinarith only [hb₁, hb₂, hsum, hpos]

end Qatlib.Concepts.DissipativeODE.DarkStability
