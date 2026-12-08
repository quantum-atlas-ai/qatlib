/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GaussSumEst02.RingEstimate.CRTGaussProduct

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.GaussSumEst02.MainResults.Source
open Qatlib.Papers.GaussSumEst02.RingEstimate
open Qatlib.Papers.GaussSumEst02.RingEstimate.CRTGaussProduct

/-- The factorization and its zero test are available to an ordinary module consumer. -/
example {I : Type} [Fintype I] [DecidableEq I] (m : I → ℕ)
    [∀ i, NeZero (m i)] [NeZero (∏ i, m i)]
    (hc : Pairwise fun i j => (m i).Coprime (m j))
    (hm : ∀ i, 1 < m i) (hN : 1 < ∏ i, m i)
    (χ : DirichletChar (∏ i, m i)) (β : ZMod (∏ i, m i)) :
    ringGaussSum χ (zmodAddChar _ hN) β = 0 ↔ ∃ i,
      ringGaussSum (crtLocalChar m hc χ i) (zmodAddChar _ (hm i))
        ((ZMod.prodEquivPi m hc) β i * crtTwist m i) = 0 :=
  ring_gauss_sum_crt_eq_zero_iff m hc hm hN χ β
