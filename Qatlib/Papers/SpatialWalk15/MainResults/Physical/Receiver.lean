/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.VacuumWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The receiver's local phase correction

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- A phase on the excitation at one receiver, fixing the vacuum and
all other sites. -/
def receiver (i : V) (q : ℂ) (x : EuclideanSpace ℂ (Option V)) :
    EuclideanSpace ℂ (Option V) :=
  WithLp.toLp 2 fun j => (if j = some i then q else 1) * x j

/-- The physical one-site phase is an isometry on the enlarged space. -/
theorem receiver_distance {q : ℂ} (hq : ‖q‖ = 1) (i : V)
    (x y : EuclideanSpace ℂ (Option V)) :
    ‖receiver i q x-receiver i q y‖ = ‖x-y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.sub_apply,receiver,← mul_sub,norm_mul]
  split <;> simp [hq]

omit [Fintype V] in
/-- The phase changes exactly the second amplitude of the encoded qubit. -/
theorem receiver_encoded (i : V) (α β q : ℂ) :
    receiver i q (encoded i α β) = encoded i α (q*β) := by
  ext1 j
  by_cases he : j = some i
  · subst j
    simp [receiver,encoded,ket_at]
  simp [receiver,encoded,ket_at,he]

/-- Correcting at the receiver recovers any input qubit up to the same
norm error as its single-excitation transfer. -/
theorem qubit_transfer (hh : H.IsHermitian) (i j : V) (α β q : ℂ)
    (hn : ‖α‖^2+‖β‖^2 = 1) (hq : ‖q‖ = 1)
    (he : ‖walk H t (ket i)-q • ket j‖ ≤ η) :
    ‖receiver j (star q) (walk (extension H) t (encoded i α β)) -
      encoded j α β‖ ≤ η := by
  have hc : star q * (β*q) = β := by
    rw [Complex.star_def,mul_comm, mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hq,one_pow,Complex.ofReal_one,mul_one]
  have hs : ‖star q‖ = 1 := by rw [norm_star,hq]
  have hu : ‖β‖ ≤ 1 := by nlinarith [sq_nonneg ‖α‖]
  have hr := encoded_error hh i j α β q he
  have hv := receiver_distance hs j (walk (extension H) t (encoded i α β)) (encoded j α (β*q))
  rw [receiver_encoded,hc] at hv
  rw [hv]
  exact hr.trans (mul_le_of_le_one_left ((norm_nonneg _).trans he) hu)

/-- At the ideal sender–receiver peak the one-site correction suffices
for exact transmission, in the zero-vacuum-energy convention. -/
theorem corrected_chain (hn : 0 < n) (α β : ℂ) (hu : ‖α‖^2+‖β‖^2 = 1) :
    receiver 2 (star (-phase (-1) (transferTime n)))
      (walk (extension (chain (ρ n))) (transferTime n) (encoded 0 α β)) =
      encoded 2 α β := by
  have he := qubit_transfer (t := transferTime n) (chain_hermitian (ρ n)) 0 2 α β
    (-phase (-1) (transferTime n)) hu (by rw [norm_neg,phase_norm])
    (show _ ≤ (0:ℝ) by rw [six_transfer hn,sub_self,norm_zero])
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
