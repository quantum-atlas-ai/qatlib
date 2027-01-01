/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Gram
public import Qatlib.Papers.OrderedInsert99.MainResults.Window.Global

@[expose] public section

/-!
# The reciprocal-conjugate factorization throughout the punctured plane
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}

open Qatlib.Papers.OrderedInsert99.MainResults.Window (outer)

/-- In the notation of Theorem 2 the factor can be chosen with at most
`n` coefficients. The Laurent identity is exact for every nonzero input,
including arguments strictly inside or outside the unit circle. -/
theorem factor_iff (n : ℕ) (q : ℤ → ℂ) :
    PaperNonnegative n q ↔ ∃ p : Fin n → ℂ,
      (laurentCoefficientPolynomial p).natDegree ≤ n - 1 ∧
      ∀ z : ℂ, z ≠ 0 → paperLaurent n q z =
        (laurentCoefficientPolynomial p).eval z *
        star ((laurentCoefficientPolynomial p).eval ((star z)⁻¹)) := by
  constructor
  · intro h
    obtain ⟨p,hd,_,hc,_,_,_⟩ := laurentCircleSpectralFactor n _ (pack_nonnegative h)
    refine ⟨p, hd, fun z hz => ?_⟩
    rw [← pack_eval h.1,complexLaurentEval_eq_matrixLaurent_of_genTrace _ _ hc,
      outer _ hz]
  · rintro ⟨p,_,hp⟩
    refine (gram_iff n q).mpr ⟨gramOuter p,gramOuter_posSemidef p,?_⟩
    intro j hj
    refine identify (n := n) (genTrace (gramOuter p)) q ?_ j hj
    intro z hz
    have h : z ≠ 0 := by intro e; simp [e] at hz
    exact (outer p h).trans (hp z h).symm

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
