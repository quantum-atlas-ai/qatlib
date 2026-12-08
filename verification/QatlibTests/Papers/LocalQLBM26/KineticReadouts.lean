module

public import Qatlib.Concepts.LatticeKinetics.CollisionStream.Conservation
public import Qatlib.Papers.CarlemanLB24.MainResults.ShearMoments
public import Qatlib.Papers.LocalQLBM26.MainResults.RelativeStreaming
public import Qatlib.Papers.EndToEndLB26.MainResults.BlockWeight

public section

/-! Consumer checks for the equilibrium row, relative addresses, and readout sector. -/
open Qatlib.Papers.CarlemanLB24.MainResults
open Qatlib.Papers.LocalQLBM26.MainResults
open Qatlib.Papers.EndToEndLB26.MainResults

example (u : ℝ) :
    shearPopulation (1/6) (1/6) 1 u - shearPopulation (1/6) (1/6) (-1) u =
    (1/6) * u := row_momentum _ _

example (x y u v : ℤ) : (relativeAddress (x+u,y+v)).2 =
    (relativeAddress (x,y)).2 + (v-u) := congrArg Prod.snd (relative_address_stream x y u v)

example (r : ℝ) (hr : 0 < r) : r / (r+r^2) = 1 / (1+r) :=
  physical_sector_fraction r hr
