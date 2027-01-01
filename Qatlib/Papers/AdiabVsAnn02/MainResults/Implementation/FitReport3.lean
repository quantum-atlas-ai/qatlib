/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitCheck
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N60
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N62
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N64
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N66
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N68
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N70
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N72
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N74
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N76
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N78
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N80
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N82
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N84
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N86
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N88
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N90
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N92
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N94
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N96
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N98
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand3N100
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact log-linear regression on the finite minima at penalty 3

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

namespace Data3

/-- Directed log enclosures in increasing bit-count order. -/
def rows : List Row :=
  [⟨60,5,628608659422374,628608659422375,7,590357417999703,590357917999704⟩,
   ⟨62,5,661398482245365,661398482245366,7,270841738384772,270842238384773⟩,
   ⟨64,6,0,0,8,641766684246554,641767184246555⟩,
   ⟨66,6,30771658666753,30771658666754,8,317007900511268,317008400511270⟩,
   ⟨68,6,60624621816434,60624621816435,9,683014202102441,683014702102443⟩,
   ⟨70,6,89612158689687,89612158689688,9,353631973440086,353632473440088⟩,
   ⟨72,6,117783035656383,117783035656384,9,22137010360608,22137510360610⟩,
   ⟨74,6,145182009844497,145182009844498,10,381794335321596,381794835321598⟩,
   ⟨76,6,171850256926659,171850256926660,10,46417827739361,46418327739363⟩,
   ⟨78,6,197825743329919,197825743329920,11,402401504539834,402402004539837⟩,
   ⟨80,6,223143551314209,223143551314210,11,63542961049396,63543461049401⟩,
   ⟨82,6,247836163904581,247836163904582,12,416221589440265,416222089440269⟩,
   ⟨84,6,271933715483641,271933715483642,12,74221813243949,74222313243957⟩,
   ⟨86,6,295464212893835,295464212893836,13,423911129518325,423911629518333⟩,
   ⟨88,6,318453731118534,318453731118535,13,79063192173220,79063692173230⟩,
   ⟨90,6,340926586970593,340926586970594,14,426035723963767,426036223963777⟩,
   ⟨92,6,362905493689368,362905493689369,14,78593487321172,78593987321206⟩,
   ⟨94,6,384411698910332,384411698910333,15,423086098787480,423086598787512⟩,
   ⟨96,6,405465108108164,405465108108165,15,73270914957576,73271414957628⟩,
   ⟨98,6,426084395310900,426084395310901,16,415490772814120,415491272814188⟩,
   ⟨100,6,446287102628419,446287102628420,16,63496810790487,63497310790551⟩]

private theorem record60 : Row.Sound 3 ⟨60,5,628608659422374,628608659422375,7,590357417999703,590357917999704⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 8127345896016798) (U := 8127349959690763)
    (by decide) (by decide) (by decide) F3N60.enclosure (by decide +kernel)

private theorem record62 : Row.Sound 3 ⟨62,5,661398482245365,661398482245366,7,270841738384772,270842238384773⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 5904523385007764) (U := 5904526337270196)
    (by decide) (by decide) (by decide) F3N62.enclosure (by decide +kernel)

private theorem record64 : Row.Sound 3 ⟨64,6,0,0,8,641766684246554,641767184246555⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 4278046575835740) (U := 4278048714859564)
    (by decide) (by decide) (by decide) F3N64.enclosure (by decide +kernel)

private theorem record66 : Row.Sound 3 ⟨66,6,30771658666753,30771658666754,8,317007900511268,317008400511270⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 3091751361971100) (U := 3091752907847169)
    (by decide) (by decide) (by decide) F3N66.enclosure (by decide +kernel)

private theorem record68 : Row.Sound 3 ⟨68,6,60624621816434,60624621816435,9,683014202102441,683014702102443⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 2229097589506668) (U := 2229098704055743)
    (by decide) (by decide) (by decide) F3N68.enclosure (by decide +kernel)

private theorem record70 : Row.Sound 3 ⟨70,6,89612158689687,89612158689688,9,353631973440086,353632473440088⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 1603541477269697) (U := 1603542279040637)
    (by decide) (by decide) (by decide) F3N70.enclosure (by decide +kernel)

private theorem record72 : Row.Sound 3 ⟨72,6,117783035656383,117783035656384,9,22137010360608,22137510360610⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 1151101883786256) (U := 1151102459337343)
    (by decide) (by decide) (by decide) F3N72.enclosure (by decide +kernel)

private theorem record74 : Row.Sound 3 ⟨74,6,145182009844497,145182009844498,10,381794335321596,381794835321598⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 824671451846855) (U := 824671864182685)
    (by decide) (by decide) (by decide) F3N74.enclosure (by decide +kernel)

private theorem record76 : Row.Sound 3 ⟨76,6,171850256926659,171850256926660,10,46417827739361,46418327739363⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 589696831103230) (U := 589697125951720)
    (by decide) (by decide) (by decide) F3N76.enclosure (by decide +kernel)

private theorem record78 : Row.Sound 3 ⟨78,6,197825743329919,197825743329920,11,402401504539834,402402004539837⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 420920952802346) (U := 420921163262876)
    (by decide) (by decide) (by decide) F3N78.enclosure (by decide +kernel)

private theorem record80 : Row.Sound 3 ⟨80,6,223143551314209,223143551314210,11,63542961049396,63543461049401⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 299941216962435) (U := 299941366933082)
    (by decide) (by decide) (by decide) F3N80.enclosure (by decide +kernel)

private theorem record82 : Row.Sound 3 ⟨82,6,247836163904581,247836163904582,12,416221589440265,416222089440269⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 213389249383988) (U := 213389356078640)
    (by decide) (by decide) (by decide) F3N82.enclosure (by decide +kernel)

private theorem record84 : Row.Sound 3 ⟨84,6,271933715483641,271933715483642,12,74221813243949,74222313243957⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 151580704128471) (U := 151580779918843)
    (by decide) (by decide) (by decide) F3N84.enclosure (by decide +kernel)

private theorem record86 : Row.Sound 3 ⟨86,6,295464212893835,295464212893836,13,423911129518325,423911629518333⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 107518219760125) (U := 107518273519249)
    (by decide) (by decide) (by decide) F3N86.enclosure (by decide +kernel)

private theorem record88 : Row.Sound 3 ⟨88,6,318453731118534,318453731118535,13,79063192173220,79063692173230⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 76158171536040) (U := 76158209615136)
    (by decide) (by decide) (by decide) F3N88.enclosure (by decide +kernel)

private theorem record90 : Row.Sound 3 ⟨90,6,340926586970593,340926586970594,14,426035723963767,426036223963777⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 53873447603943) (U := 53873474540674)
    (by decide) (by decide) (by decide) F3N90.enclosure (by decide +kernel)

private theorem record92 : Row.Sound 3 ⟨92,6,362905493689368,362905493689369,14,78593487321172,78593987321206⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 38061204036570) (U := 38061223067178)
    (by decide) (by decide) (by decide) F3N92.enclosure (by decide +kernel)

private theorem record94 : Row.Sound 3 ⟨94,6,384411698910332,384411698910333,15,423086098787480,423086598787512⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 26857387626789) (U := 26857401055487)
    (by decide) (by decide) (by decide) F3N94.enclosure (by decide +kernel)

private theorem record96 : Row.Sound 3 ⟨96,6,405465108108164,405465108108165,15,73270914957576,73271414957628⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 18929579350645) (U := 18929588815438)
    (by decide) (by decide) (by decide) F3N96.enclosure (by decide +kernel)

private theorem record98 : Row.Sound 3 ⟨98,6,426084395310900,426084395310901,16,415490772814120,415491272814188⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 13327084871479) (U := 13327091535024)
    (by decide) (by decide) (by decide) F3N98.enclosure (by decide +kernel)

private theorem record100 : Row.Sound 3 ⟨100,6,446287102628419,446287102628420,16,63496810790487,63497310790551⟩ := by
  exact Row.sound (B := 288230376151711744)
    (L := 9372730466157) (U := 9372735152524)
    (by decide) (by decide) (by decide) F3N100.enclosure (by decide +kernel)

private theorem accepted : (totals rows).check 202057668 202058256 = true := by
  decide +kernel

/-- The sample sizes coincide with the displayed even grid. -/
theorem grid : rows.map Row.n = sizes := by decide +kernel

/-- All rows were verified at the indicated bit counts. -/
theorem checked : ∀ w ∈ rows, w.Sound 3 := by
  intro w hw
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact record60
  · exact record62
  · exact record64
  · exact record66
  · exact record68
  · exact record70
  · exact record72
  · exact record74
  · exact record76
  · exact record78
  · exact record80
  · exact record82
  · exact record84
  · exact record86
  · exact record88
  · exact record90
  · exact record92
  · exact record94
  · exact record96
  · exact record98
  · exact record100

/-- The global least-squares coefficient on the indicated 21 exact continuous
minima at penalty 3 is enclosed on a scale of one billion. -/
theorem rate : Report 3 202057668 202058256 := by
  exact report grid checked accepted

end Data3

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
