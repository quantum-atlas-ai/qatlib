module

public import Qatlib.Papers.AllPairsShad23.PairSector

/-! # Exact measurements for one matched pair -/

public section

set_option autoImplicit false

namespace QatlibTests.Papers.AllPairsShad23

open Qatlib.Papers.AllPairsShad23.PairSector

/-- The slot-wise measurement on the actual three occupation sectors has the displayed channel. -/
theorem pair_channel (vacuum : ℂ) (active : Matrix (Fin 2) (Fin 2) ℂ) (filled : ℂ) :
    sectors vacuum active filled =
      (vacuum, (1 / 3 : ℂ) • (active + Matrix.trace active • 1), filled) :=
  sectors_eq vacuum active filled

/-- The transition-score moment depends on the diagonal sector weight. -/
theorem occupation_moment (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    transitionMoment ρ = (3 / 2) * (Matrix.trace ρ).re :=
  transitionMoment_eq ρ

end QatlibTests.Papers.AllPairsShad23
