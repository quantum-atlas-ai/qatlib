module

import Qatlib.Foundations.SpectralForms.MomentGram.SymmetricMap

/-!
# Consumers of finite-density Krylov moments

The Zhang–Tong test uses the actual independent commutator iterates from
arXiv:2503.01697v1, supplement Proposition 6. The Wang et al. test bounds
the independent order by the count of distinct pair sums in Theorem 3 of
arXiv:2602.17361v2, including zeros in the density spectrum. These
statements concern the population quantities before noisy measurements.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.KrylovMomentGram

open Matrix Finset
open Qatlib.Foundations.SpectralForms.MomentGram

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Zhang and Tong's positive population matrix follows from actual independent Krylov iterates. -/
theorem zhang_hankel (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (n : ℕ)
    (h : LinearIndependent ℝ (fun a : Fin n => (symmMap p)^[a.val] (commSource p H))) :
    (Matrix.of (fun i j : Fin n => sourceMoment p H (i.val + j.val + 1))).PosDef := by
  apply (source_pd_iff p hp H n).2
  rw [active_means_eq p hp H]
  exact (orbit_indep_iff p hp H n).1 h

/-- The set of positive-order combinations in Wang et al. is bounded by
the number of distinct undivided pair sums from unequal eigenvalues. -/
theorem wang_pair_bound (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (n : ℕ)
    (h : LinearIndependent ℝ (fun a : Fin n => (symmMap p)^[a.val] (commSource p H))) :
    n ≤ ((Finset.univ.filter (fun t : D × D => p t.1 ≠ p t.2)).image
      (fun t => p t.1 + p t.2)).card :=
  order_le_sums p hp H n h

/-- A commuting generator gives a singular positive-order moment matrix. -/
theorem commuting_zero (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (n : ℕ) (hn : 0 < n) :
    (Matrix.of (fun i j : Fin n =>
      sourceMoment p (0 : Matrix D D ℂ) (i.val + j.val + 1))).det = 0 := by
  apply excess_det_zero p hp 0 n
  classical
  simpa [activeMeans] using hn

end QatlibTests.KrylovMomentGram
