/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Axes
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The plotted slope of Figure 5 at the resolution of the original PDF

Each diamond contributes its horizontal and vertical center coordinates
from the vector stream of page 10 of quant-ph/0201031v1. The result is
an unweighted fit of these displayed points. It does not establish that
a specified Hamiltonian generated them.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

namespace Plot

/-- The 87 closed diamonds in the page-ten content stream, in path order. -/
def samples : Data :=
  [(227700,683690),(230750,681440),(233750,679190),(236750,676990),(239750,674790),
   (242700,672590),(245650,670440),(248550,668240),(251450,666140),(254300,663990),
   (257150,661890),(259950,659790),(262750,657740),(265550,655640),(268300,653590),
   (271050,651540),(273800,649540),(276500,647540),(279150,645540),(281850,643540),
   (284500,641590),(287100,639640),(289700,637690),(292300,635740),(294900,633840),
   (297450,631940),(300000,630040),(302500,628140),(305000,626290),(307500,624390),
   (310000,622540),(312450,620740),(314900,618890),(317350,617090),(319750,615290),
   (322150,613490),(324500,611690),(326900,609940),(329250,608190),(331600,606440),
   (333900,604690),(336200,602940),(338500,601240),(340800,599541),(343050,597840),
   (345350,596140),(347550,594441),(349800,592791),(352000,591090),(354250,589440),
   (356400,587790),(358600,586191),(360750,584541),(362900,582940),(365050,581340),
   (367200,579741),(369300,578140),(371450,576540),(373500,574990),(375600,573390),
   (377700,571840),(379750,570291),(381800,568740),(383850,567240),(385850,565690),
   (387900,564190),(389900,562641),(391900,561141),(393900,559641),(395850,558190),
   (397800,556690),(399800,555240),(401700,553740),(403650,552291),(405600,550840),
   (407500,549390),(409400,547941),(411300,546540),(413200,545091),(415100,543690),
   (416950,542290),(418800,540840),(420650,539490),(422500,538090),(424350,536691),
   (426150,535290),(428000,533940)]

/-- Integer sufficient statistics of all the plotted markers. -/
theorem moments : sums samples = ⟨87,29270200,52430894,10141419790000,17420031141250,31762092377134⟩ := by
  decide +kernel

/-- Exact slope of the least-squares fit to the points with calibrated axes. -/
theorem slope : BestSlope samples (-39387291196303/83066469492500) := by
  rw [show (-39387291196303:ℝ)/83066469492500 =
    (-382400885401/511178273800)*2678/4225 by norm_num]
  refine best (v := 2183591050837651/2555891369) ?_
  rw [moments]
  exact fit (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The fitted slope of the displayed series rounds strictly to −0.474. -/
theorem reported : ∃ x : ℝ, BestSlope samples x ∧ -0.4745 < x ∧ x < -0.4735 :=
  ⟨_,slope,by norm_num,by norm_num⟩

end Plot

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
