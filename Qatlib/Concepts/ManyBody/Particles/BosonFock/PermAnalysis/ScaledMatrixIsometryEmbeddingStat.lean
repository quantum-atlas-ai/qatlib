/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.BosonFock.BosonOperators.BosonPermanent
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Qatlib.Concepts.BosonFock.PermAnalysis

open Qatlib

open scoped Matrix

def ScaledMatrixIsometryEmbedding : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ), 0 ≤ ε →
    (∀ v : Fin n → ℂ,
      ε * Real.sqrt (∑ i, Complex.normSq ((X *ᵥ v) i))
        ≤ Real.sqrt (∑ i, Complex.normSq (v i))) →
    ∃ W : Matrix (Fin (2 * n)) (Fin n) ℂ,
      Wᴴ * W = 1 ∧
      ∀ i j, W (Fin.castLE (by omega) i) j = (ε : ℂ) * X i j

end Qatlib.Concepts.BosonFock.PermAnalysis
