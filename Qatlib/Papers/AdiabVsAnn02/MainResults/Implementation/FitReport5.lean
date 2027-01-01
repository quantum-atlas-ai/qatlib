/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitCheck
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N60
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N62
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N64
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N66
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N68
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N70
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N72
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N74
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N76
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N78
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N80
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N82
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N84
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N86
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N88
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N90
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N92
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N94
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N96
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N98
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand5N100
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact log-linear regression on the finite minima at penalty 5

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

namespace Data5

/-- Directed log enclosures in increasing bit-count order. -/
def rows : List Row :=
  [⟨60,5,628608659422374,628608659422375,31,189630810757674,189631310757675⟩,
   ⟨62,5,661398482245365,661398482245366,33,670110895579485,670111395579486⟩,
   ⟨64,6,0,0,34,454750038485764,454750538485765⟩,
   ⟨66,6,30771658666753,30771658666754,35,236864026837801,236864526837802⟩,
   ⟨68,6,60624621816434,60624621816435,36,16606113243768,16606613243769⟩,
   ⟨70,6,89612158689687,89612158689688,38,487263186566922,487263686566923⟩,
   ⟨72,6,117783035656383,117783035656384,39,262668600461856,262669100461857⟩,
   ⟨74,6,145182009844497,145182009844498,40,36086591684571,36087091684572⟩,
   ⟨76,6,171850256926659,171850256926660,42,500771892614040,500772392614041⟩,
   ⟨78,6,197825743329919,197825743329920,43,270529191624457,270529691624458⟩,
   ⟨80,6,223143551314209,223143551314210,44,38597089802418,38597589802419⟩,
   ⟨82,6,247836163904581,247836163904582,46,498207323271273,498207823271274⟩,
   ⟨84,6,271933715483641,271933715483642,47,263143892194429,263144392194430⟩,
   ⟨86,6,295464212893835,295464212893836,48,26626734852047,26627234852048⟩,
   ⟨88,6,318453731118534,318453731118535,50,481870707888919,481871207888920⟩,
   ⟨90,6,340926586970593,340926586970594,51,242644507168458,242645007168459⟩,
   ⟨92,6,362905493689368,362905493689369,52,2154162203728,2154662203729⟩,
   ⟨94,6,384411698910332,384411698910333,54,453601860808926,453602360808927⟩,
   ⟨96,6,405465108108164,405465108108165,55,210744734730454,210745234730455⟩,
   ⟨98,6,426084395310900,426084395310901,57,659925416741285,659925916741286⟩,
   ⟨100,6,446287102628419,446287102628420,58,414894859385422,414895359385423⟩]

private theorem record60 : Row.Sound 5 ⟨60,5,628608659422374,628608659422375,31,189630810757674,189631310757675⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 1461353445391176064017640) (U := 1461354176068081428832014)
    (by decide) (by decide) (by decide) F5N60.enclosure (by decide +kernel)

private theorem record62 : Row.Sound 5 ⟨62,5,661398482245365,661398482245366,33,670110895579485,670111395579486⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 590697490751348327729826) (U := 590697786100167540608794)
    (by decide) (by decide) (by decide) F5N62.enclosure (by decide +kernel)

private theorem record64 : Row.Sound 5 ⟨64,6,0,0,34,454750038485764,454750538485765⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 238125057827622399580304) (U := 238125176890181079031175)
    (by decide) (by decide) (by decide) F5N64.enclosure (by decide +kernel)

private theorem record66 : Row.Sound 5 ⟨66,6,30771658666753,30771658666754,35,236864026837801,236864526837802⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 95752122653374732606441) (U := 95752170529448028312132)
    (by decide) (by decide) (by decide) F5N66.enclosure (by decide +kernel)

private theorem record68 : Row.Sound 5 ⟨68,6,60624621816434,60624621816435,36,16606113243768,16606613243769⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 38411531053378509801570) (U := 38411550259148837933408)
    (by decide) (by decide) (by decide) F5N68.enclosure (by decide +kernel)

private theorem record70 : Row.Sound 5 ⟨70,6,89612158689687,89612158689688,38,487263186566922,487263686566923⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 15374655617316060827771) (U := 15374663304645791318235)
    (by decide) (by decide) (by decide) F5N70.enclosure (by decide +kernel)

private theorem record72 : Row.Sound 5 ⟨72,6,117783035656383,117783035656384,39,262668600461856,262669100461857⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 6140945053990349763969) (U := 6140948124463644377469)
    (by decide) (by decide) (by decide) F5N72.enclosure (by decide +kernel)

private theorem record74 : Row.Sound 5 ⟨74,6,145182009844497,145182009844498,40,36086591684571,36087091684572⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 2447946374492875309758) (U := 2447947598466368549570)
    (by decide) (by decide) (by decide) F5N74.enclosure (by decide +kernel)

private theorem record76 : Row.Sound 5 ⟨76,6,171850256926659,171850256926660,42,500771892614040,500772392614041⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 973984780117237691394) (U := 973985267109749498142)
    (by decide) (by decide) (by decide) F5N76.enclosure (by decide +kernel)

private theorem record78 : Row.Sound 5 ⟨78,6,197825743329919,197825743329920,43,270529191624457,270529691624458⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 386837920724787198177) (U := 386838114143795915324)
    (by decide) (by decide) (by decide) F5N78.enclosure (by decide +kernel)

private theorem record80 : Row.Sound 5 ⟨80,6,223143551314209,223143551314210,44,38597089802418,38597589802419⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 153381228745786085292) (U := 153381305436419630844)
    (by decide) (by decide) (by decide) F5N80.enclosure (by decide +kernel)

private theorem record82 : Row.Sound 5 ⟨82,6,247836163904581,247836163904582,46,498207323271273,498207823271274⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 60718133051888281467) (U := 60718163410962397181)
    (by decide) (by decide) (by decide) F5N82.enclosure (by decide +kernel)

private theorem record84 : Row.Sound 5 ⟨84,6,271933715483641,271933715483642,47,263143892194429,263144392194430⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 23999470656801540543) (U := 23999482656539868880)
    (by decide) (by decide) (by decide) F5N84.enclosure (by decide +kernel)

private theorem record86 : Row.Sound 5 ⟨86,6,295464212893835,295464212893836,48,26626734852047,26627234852048⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 9472259139412363676) (U := 9472263875543117415)
    (by decide) (by decide) (by decide) F5N86.enclosure (by decide +kernel)

private theorem record88 : Row.Sound 5 ⟨88,6,318453731118534,318453731118535,50,481870707888919,481871207888920⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 3733391418925863026) (U := 3733393285622039164)
    (by decide) (by decide) (by decide) F5N88.enclosure (by decide +kernel)

private theorem record90 : Row.Sound 5 ⟨90,6,340926586970593,340926586970594,51,242644507168458,242645007168459⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 1469531535801794169) (U := 1469532270567745763)
    (by decide) (by decide) (by decide) F5N90.enclosure (by decide +kernel)

private theorem record92 : Row.Sound 5 ⟨92,6,362905493689368,362905493689369,52,2154162203728,2154662203729⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 577703880737392761) (U := 577704169589405344)
    (by decide) (by decide) (by decide) F5N92.enclosure (by decide +kernel)

private theorem record94 : Row.Sound 5 ⟨94,6,384411698910332,384411698910333,54,453601860808926,453602360808927⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 226833157399588339) (U := 226833270816195394)
    (by decide) (by decide) (by decide) F5N94.enclosure (by decide +kernel)

private theorem record96 : Row.Sound 5 ⟨96,6,405465108108164,405465108108165,55,210744734730454,210745234730455⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 88962101320014890) (U := 88962145801076672)
    (by decide) (by decide) (by decide) F5N96.enclosure (by decide +kernel)

private theorem record98 : Row.Sound 5 ⟨98,6,426084395310900,426084395310901,57,659925416741285,659925916741286⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 34851520708087523) (U := 34851538133852235)
    (by decide) (by decide) (by decide) F5N98.enclosure (by decide +kernel)

private theorem record100 : Row.Sound 5 ⟨100,6,446287102628419,446287102628420,58,414894859385422,414895359385423⟩ := by
  exact Row.sound (B := 1298074214633706907132624082305024)
    (L := 13638804939241506) (U := 13638811758645682)
    (by decide) (by decide) (by decide) F5N100.enclosure (by decide +kernel)

private theorem accepted : (totals rows).check 495058485 495059072 = true := by
  decide +kernel

/-- The sample sizes coincide with the displayed even grid. -/
theorem grid : rows.map Row.n = sizes := by decide +kernel

/-- All rows were verified at the indicated bit counts. -/
theorem checked : ∀ w ∈ rows, w.Sound 5 := by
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
minima at penalty 5 is enclosed on a scale of one billion. -/
theorem rate : Report 5 495058485 495059072 := by
  exact report grid checked accepted

end Data5

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
