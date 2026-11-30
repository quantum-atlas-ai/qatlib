/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.ChemTrotter.FermionModel.ParticleNumberBlocks

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.ChemTrotter.FermionModel

-- An arbitrary one- and two-body coefficient table has zero cross-sector matrix elements.
example {n : ℕ} (h : Fin n × Fin n → ℂ) (g : (Fin n × Fin n) × (Fin n × Fin n) → ℂ)
    (x y : Reg n) (hne : occupiedModes x ≠ occupiedModes y) :
    electronicHamiltonian h g x y = 0 :=
  electronic_off_sector_zero h g x y hne
