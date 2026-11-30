/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.YepezCovariant.LatticeStep

set_option warningAsError true

open Qatlib.Papers.YepezCovariant
open scoped Matrix Matrix.Norms.Frobenius Topology

example (p m ell tau : ℝ) :
    streamMode (ell * p) * collideMode (ell * p) (m * tau) = modeStep p m ell tau :=
  stream_collide_eq_mode_step p m ell tau

example (p m : ℝ) :
    Filter.Tendsto
      (fun t : ℝ => ‖t⁻¹ •
        (streamMode (t * p) * collideMode (t * p) (m * t) - 1) - diracGenerator p m‖)
      (𝓝[>] 0) (𝓝 0) :=
  stream_collide_dirac_limit p m
