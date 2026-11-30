/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Translation on the periodic photon register

[MizutaFujii2023TimePeriodic], [fixed preprint](https://arxiv.org/pdf/2209.05048v3),
Appendix B.1 Eq. (166), writes the periodic interaction-picture
Hamiltonian as a sum of photon shifts with system-valued coefficients.
An entry depends on the difference of the two photon labels. This
covariance persists under multiplication and every finite power.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.TimePeriodic22

variable {G I R : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [Semiring R]

/-- Add the same photon displacement while keeping the system coordinate. -/
def photonShift (s : G) : G × I ≃ G × I where
  toFun p := (p.1 + s, p.2)
  invFun p := (p.1 - s, p.2)
  left_inv := by rintro ⟨a, i⟩; simp
  right_inv := by rintro ⟨a, i⟩; simp

/-- Matrix whose photon offset selects a coefficient on the system register. -/
def periodicSambe (H : G → Matrix I I R) : Matrix (G × I) (G × I) R :=
  fun p q => H (q.1 - p.1) p.2 q.2

/-- Entry invariance under simultaneous photon translation. -/
def PhotonInvariant (M : Matrix (G × I) (G × I) R) : Prop :=
  ∀ s p q, M (photonShift s p) (photonShift s q) = M p q

omit [Fintype G] [Fintype I] [Semiring R] in
/-- Every periodic coefficient matrix used in Eq. (166) is translation invariant. -/
theorem periodic_sambe_invariant (H : G → Matrix I I R) : PhotonInvariant (periodicSambe H) := by
  intro s p q
  simp [periodicSambe, photonShift, add_sub_add_right_eq_sub]

/-- Translation invariance persists under the sum over intermediate matrix indices. -/
theorem photon_invariant_mul (A B : Matrix (G × I) (G × I) R)
    (hA : PhotonInvariant A) (hB : PhotonInvariant B) : PhotonInvariant (A * B) := by
  intro s p q
  simp only [Matrix.mul_apply]
  let f := fun r => A (photonShift s p) r * B r (photonShift s q)
  rw [← Equiv.sum_comp (photonShift (I := I) s) f]
  exact Finset.sum_congr rfl fun r _ => by dsimp [f]; rw [hA s p r, hB s r q]

/-- Each finite power of the periodic Sambe matrix retains photon translation symmetry. -/
theorem periodic_sambe_pow_invariant [DecidableEq G] [DecidableEq I]
    (H : G → Matrix I I R) (n : ℕ) : PhotonInvariant (periodicSambe H ^ n) := by
  induction n with
  | zero =>
    intro s p q
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    exact photon_invariant_mul _ _ ih (periodic_sambe_invariant H)

end Qatlib.Papers.TimePeriodic22
