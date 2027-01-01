/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band00
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band03
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band07
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band12
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band17
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band22
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band26
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band29
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band32
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band35
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band39
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band44
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Band49
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.SamplePoint

@[expose] public section

/-!
# Exact lower and upper comparisons for the detuned oscillator
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Hermite Hermite.NumberData

/-- The adjacent closed intervals give the lower bound 0.57826247392 on [−22, 0.20308054]. -/
theorem lower_left : Bound (-22000000000000) 203080540000 578262473920 :=
  (Bound.join (Bound.join band00 (Bound.join band03 band07)) (Bound.join band12 (Bound.join band17 band22)))

/-- The adjacent closed intervals give the lower bound 0.57826247351 on [0.20308054, 0.20328054]. -/
theorem lower_middle : Bound 203080540000 203280540000 578262473510 :=
  (Bound.join band26 band29)

/-- The adjacent closed intervals give the lower bound 0.57826247392 on [0.20328054, 36]. -/
theorem lower_right : Bound 203280540000 36000000000000 578262473920 :=
  (Bound.join (Bound.join band32 band35) (Bound.join band39 (Bound.join band44 band49)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
