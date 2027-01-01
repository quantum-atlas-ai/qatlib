/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full complex spectrum of a real symmetric Hamiltonian

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


/-- The Hamiltonian acting on complex amplitudes in the same basis. -/
def liftReal (H : Matrix V V ℝ) : Matrix V V ℂ := H.map Complex.ofRealHom

omit [Fintype V] [DecidableEq V] in
/-- Real symmetry gives Hermiticity over the complex field. -/
theorem lift_hermitian (h : H.IsHermitian) : (liftReal H).IsHermitian := by
  exact h.map _ (by intro r; simp)

/-- Complexifying preserves all the ordered eigenvalues, including multiplicities. -/
theorem lift_levels (h : H.IsHermitian) :
    (lift_hermitian h).eigenvalues₀ = h.eigenvalues₀ := by
  apply List.ofFn_injective
  rw [← (lift_hermitian h).sort_roots_charpoly_eq_eigenvalues₀,
    ← h.sort_roots_charpoly_eq_eigenvalues₀,liftReal,Matrix.charpoly_map,
    h.splits_charpoly.roots_map,Multiset.map_map]
  rfl

/-- The arbitrary index type used for amplitudes gets the same reindexed list. -/
theorem lift_list (h : H.IsHermitian) :
    (lift_hermitian h).eigenvalues = h.eigenvalues := by
  funext i
  exact congrFun (lift_levels h) ((ordering V).symm i)

/-- The least complex spectral level in Rayleigh ordering. -/
def complexLow [Nonempty V] {K : Matrix V V ℂ} (h : K.IsHermitian) :=
  h.eigenvalues (bottomIndex V)

/-- Ground energy is unchanged under complexification. -/
theorem lift_low [Nonempty V] (h : H.IsHermitian) :
    complexLow (lift_hermitian h) = low h := by
  rw [complexLow,lift_list,low]

/-- The gap of the actual complex operator is the same. -/
theorem lift_gap [Nonempty V] (h : H.IsHermitian) :
    (lift_hermitian h).eigenvalues (nextIndex V) - complexLow (lift_hermitian h) =
      second h - low h := by
  rw [lift_list,lift_low,second]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
