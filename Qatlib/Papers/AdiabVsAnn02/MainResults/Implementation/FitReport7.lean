/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitCheck
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N60
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N62
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N64
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N66
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N68
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N70
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N72
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N74
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N76
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N78
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N80
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N82
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N84
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N86
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N88
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N90
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N92
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N94
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N96
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N98
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBand7N100
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact log-linear regression on the finite minima at penalty 7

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

namespace Data7

/-- Directed log enclosures in increasing bit-count order. -/
def rows : List Row :=
  [⟨60,5,628608659422374,628608659422375,49,552862005928551,552862505928552⟩,
   ⟨62,5,661398482245365,661398482245366,51,620859101713638,620859601713639⟩,
   ⟨64,6,0,0,53,686158640798325,686159140798326⟩,
   ⟨66,6,30771658666753,30771658666754,54,55782406603938,55782906603939⟩,
   ⟨68,6,60624621816434,60624621816435,56,116178326597876,116178826597877⟩,
   ⟨70,6,89612158689687,89612158689688,58,174339205229188,174339705229189⟩,
   ⟨72,6,117783035656383,117783035656384,60,230393002250296,230393502250297⟩,
   ⟨74,6,145182009844497,145182009844498,62,284456991526833,284457491526834⟩,
   ⟨76,6,171850256926659,171850256926660,64,336638918939987,336639418939988⟩,
   ⟨78,6,197825743329919,197825743329920,66,387038007553702,387038507553703⟩,
   ⟨80,6,223143551314209,223143551314210,68,435745833606855,435746333606856⟩,
   ⟨82,6,247836163904581,247836163904582,70,482847092755916,482847592755917⟩,
   ⟨84,6,271933715483641,271933715483642,72,528420272668163,528420772668164⟩,
   ⟨86,6,295464212893835,295464212893836,74,572538245375235,572538745375236⟩,
   ⟨88,6,318453731118534,318453731118535,76,615268790608450,615269290608451⟩,
   ⟨90,6,340926586970593,340926586970594,78,656675059547830,656675559547831⟩,
   ⟨92,6,362905493689368,362905493689369,79,3668806386274,3669306386275⟩,
   ⟨94,6,384411698910332,384411698910333,81,42599477815779,42599977815780⟩,
   ⟨96,6,405465108108164,405465108108165,83,80371457776693,80371957776694⟩,
   ⟨98,6,426084395310900,426084395310901,85,117033083570260,117033583570261⟩,
   ⟨100,6,446287102628419,446287102628420,87,152629729135053,152630229135054⟩]

private theorem record60 : Row.Sound 7 ⟨60,5,628608659422374,628608659422375,49,552862005928551,552862505928552⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 137716032395425061964845052275) (U := 137716101253458474185729089919)
    (by decide) (by decide) (by decide) F7N60.enclosure (by decide +kernel)

private theorem record62 : Row.Sound 7 ⟨62,5,661398482245365,661398482245366,51,620859101713638,620859601713639⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 36851508849493513950542804170) (U := 36851527275252545137057576071)
    (by decide) (by decide) (by decide) F7N62.enclosure (by decide +kernel)

private theorem record64 : Row.Sound 7 ⟨64,6,0,0,53,686158640798325,686159140798326⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 9834550448815580369873635035) (U := 9834555366092034096777251698)
    (by decide) (by decide) (by decide) F7N64.enclosure (by decide +kernel)

private theorem record66 : Row.Sound 7 ⟨66,6,30771658666753,30771658666754,54,55782406603938,55782906603939⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 2617915333238528593242317958) (U := 2617916642196522452005079271)
    (by decide) (by decide) (by decide) F7N66.enclosure (by decide +kernel)

private theorem record68 : Row.Sound 7 ⟨68,6,60624621816434,60624621816435,56,116178326597876,116178826597877⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 695224743042619870927167290) (U := 695225090655078295351708861)
    (by decide) (by decide) (by decide) F7N68.enclosure (by decide +kernel)

private theorem record70 : Row.Sound 7 ⟨70,6,89612158689687,89612158689688,58,174339205229188,174339705229189⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 184214655215584820590071894) (U := 184214747322935455220140848)
    (by decide) (by decide) (by decide) F7N70.enclosure (by decide +kernel)

private theorem record72 : Row.Sound 7 ⟨72,6,117783035656383,117783035656384,60,230393002250296,230393502250297⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 48708868488128047877250620) (U := 48708892842568380551357728)
    (by decide) (by decide) (by decide) F7N72.enclosure (by decide +kernel)

private theorem record74 : Row.Sound 7 ⟨74,6,145182009844497,145182009844498,62,284456991526833,284457491526834⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 12853687641262012430764466) (U := 12853694068107439773127518)
    (by decide) (by decide) (by decide) F7N74.enclosure (by decide +kernel)

private theorem record76 : Row.Sound 7 ⟨76,6,171850256926659,171850256926660,64,336638918939987,336639418939988⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 3385556560310937458424285) (U := 3385558253089640808568853)
    (by decide) (by decide) (by decide) F7N76.enclosure (by decide +kernel)

private theorem record78 : Row.Sound 7 ⟨78,6,197825743329919,197825743329920,66,387038007553702,387038507553703⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 890139612956822640732575) (U := 890140058026740386623333)
    (by decide) (by decide) (by decide) F7N78.enclosure (by decide +kernel)

private theorem record80 : Row.Sound 7 ⟨80,6,223143551314209,223143551314210,68,435745833606855,435746333606856⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 233642409933230369654667) (U := 233642526754464541578396)
    (by decide) (by decide) (by decide) F7N80.enclosure (by decide +kernel)

private theorem record82 : Row.Sound 7 ⟨82,6,247836163904581,247836163904582,70,482847092755916,482847592755917⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 61227637570951372251306) (U := 61227668184777811183603)
    (by decide) (by decide) (by decide) F7N82.enclosure (by decide +kernel)

private theorem record84 : Row.Sound 7 ⟨84,6,271933715483641,271933715483642,72,528420272668163,528420772668164⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 16020633748179712616049) (U := 16020641758498589285625)
    (by decide) (by decide) (by decide) F7N84.enclosure (by decide +kernel)

private theorem record86 : Row.Sound 7 ⟨86,6,295464212893835,295464212893836,74,572538245375235,572538745375236⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 4185813677888394999577) (U := 4185815770795757170616)
    (by decide) (by decide) (by decide) F7N86.enclosure (by decide +kernel)

private theorem record88 : Row.Sound 7 ⟨88,6,318453731118534,318453731118535,76,615268790608450,615269290608451⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 1092138058325745849853) (U := 1092138604394911530018)
    (by decide) (by decide) (by decide) F7N88.enclosure (by decide +kernel)

private theorem record90 : Row.Sound 7 ⟨90,6,340926586970593,340926586970594,78,656675059547830,656675559547831⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 284577175288248973543) (U := 284577317576872189824)
    (by decide) (by decide) (by decide) F7N90.enclosure (by decide +kernel)

private theorem record92 : Row.Sound 7 ⟨92,6,362905493689368,362905493689369,79,3668806386274,3669306386275⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 74058183624076035356) (U := 74058220653177104670)
    (by decide) (by decide) (by decide) F7N92.enclosure (by decide +kernel)

private theorem record94 : Row.Sound 7 ⟨94,6,384411698910332,384411698910333,81,42599477815779,42599977815780⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 19249543761650703281) (U := 19249553386424990301)
    (by decide) (by decide) (by decide) F7N94.enclosure (by decide +kernel)

private theorem record96 : Row.Sound 7 ⟨96,6,405465108108164,405465108108165,83,80371457776693,80371957776694⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 4997635889909788765) (U := 4997638388728358426)
    (by decide) (by decide) (by decide) F7N96.enclosure (by decide +kernel)

private theorem record98 : Row.Sound 7 ⟨98,6,426084395310900,426084395310901,85,117033083570260,117033583570261⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 1296064341963045336) (U := 1296064989995378326)
    (by decide) (by decide) (by decide) F7N98.enclosure (by decide +kernel)

private theorem record100 : Row.Sound 7 ⟨100,6,446287102628419,446287102628420,87,152629729135053,152630229135054⟩ := by
  exact Row.sound (B := 22300745198530623141535718272648361505980416)
    (L := 335757712701837937) (U := 335757880580736258)
    (by decide) (by decide) (by decide) F7N100.enclosure (by decide +kernel)

private theorem accepted : (totals rows).check 701348042 701348629 = true := by
  decide +kernel

/-- The sample sizes coincide with the displayed even grid. -/
theorem grid : rows.map Row.n = sizes := by decide +kernel

/-- All rows were verified at the indicated bit counts. -/
theorem checked : ∀ w ∈ rows, w.Sound 7 := by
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
minima at penalty 7 is enclosed on a scale of one billion. -/
theorem rate : Report 7 701348042 701348629 := by
  exact report grid checked accepted

end Data7

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
