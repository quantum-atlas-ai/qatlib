module

public import Qatlib.Papers.PhotonicThom26.MainResults.OneMode

/-! # The one-mode photon sector at vacuum and at positive occupation -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.PhotonicOneMode
open Qatlib.Papers.PhotonicThom26.MainResults.OneMode

/-- For vacuum the measured channel fixes every operator for any unitary phase. -/
public theorem vacuum_readout (z : ℂ) (hz : z * star z = 1)
    (A : Matrix (Fin 1) (Fin 1) ℂ) : snapshotChannel (phaseGate z 0) A = A :=
  one_mode_channel 0 z hz A

/-- Two photons in a single mode still give exactly one PNR occupation label. -/
public theorem two_photon_occupation (a b : Occupation 2) : a = b :=
  (occupationEquiv 2).injective (Subsingleton.elim _ _)

end QatlibTests.PhotonicOneMode
