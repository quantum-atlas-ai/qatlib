/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SublinearEnt21.ProjectedSpec

set_option warningAsError true

namespace QatlibTests.SublinearEntropyRegression

open Qatlib.Concepts.SpectralEntropy.Spectrum
open Qatlib.Papers.SublinearEnt21.ProjectedSpec

/-- The public API exposes both support rank and ambient-dimension rescaling. -/
theorem spectral_readout {n : Nat} (spectrum : EigenSpectrum n) (i : Fin n) :
    spectrum.supportRank ≤ n ∧
      spectrum.value i = n * scaledSingularValue spectrum i ^ 2 :=
  ⟨support_rank_le_dimension spectrum, eigenvalue_eq_dimension_mul_singular_sq spectrum i⟩

end QatlibTests.SublinearEntropyRegression
