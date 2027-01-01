/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SeveralEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Probabilities of the communication hypotheses

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- Cost of the common event for normalized adjacency. -/
def missing (m : ℕ) := chance (density m)
  {G : Sample m | ¬ ∃ v a t, Controls G v a t}

/-- Cost of fixed-site separation. -/
def pathError (m : ℕ) := small m^112+small m^96+small m^80

/-- Cost of either a local or a degree-difference exception on a pair. -/
def pairError (m : ℕ) := missing m+(pathError m+(small m^80+(small m^80+20/m)))

/-- Cost of any of the pair or triangle exceptions for the three sites. -/
def tripleError (m : ℕ) :=
  missing m+((pathError m+(pathError m+pathError m))+(small m^80+(small m^80+small m^80)))

/-- Both failure probabilities tend to zero uniformly in the
predetermined labels. -/
theorem communication_limit :
    Tendsto pairError atTop (𝓝 0) ∧ Tendsto tripleError atTop (𝓝 0) := by
  have hm : Tendsto missing atTop (𝓝 0) := controls
  have ht : Tendsto (fun m => small m^80) atTop (𝓝 0) := by simpa using small_limit.pow 80
  have hp : Tendsto pathError atTop (𝓝 0) := path_limit
  have hc : Tendsto (fun m : ℕ => 20/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 20
  unfold pairError tripleError
  exact ⟨by simpa using hm.add (hp.add (ht.add (ht.add hc))),
    by simpa using hm.add ((hp.add (hp.add hp)).add (ht.add (ht.add ht)))⟩

/-- The degree and support estimates apply to a fixed pair on the
same sample as the operator bounds. -/
theorem pair_event (hm : 4 ≤ m) (h : i ≠ j) :
    chance (density m) {G : Sample m | ¬ ((∃ v a t, Controls G v a t) ∧ Separated G i j)} ≤
      pairError m := by
  have hn : 0 < m := by omega
  have he : chance (density m)
      {G : Sample m | ¬ window m < |valence G i-valence G j|} ≤ 20/(m:ℝ) := by
    simp only [not_lt]
    exact separated_pair hm h
  exact failed_and (P := fun G => ∃ v a t, Controls G v a t) (le_refl (missing m)) (failed_and (rare_path hn h)
    (failed_and (rare_triangle hn i) (failed_and (rare_triangle hn j) he)))

/-- The three marked potentials have separated supports with high
probability; there is no need to compare the two receivers' degrees. -/
theorem triple_event (hm : 0 < m) {l : Site m} (hl : l ≠ i) (hr : l ≠ j) (hf : i ≠ j) :
    chance (density m) {G : Sample m | ¬ ((∃ v a t, Controls G v a t) ∧ IsolatedTriple G l i j)}
      ≤ tripleError m :=
  failed_and (P := fun G => ∃ v a t, Controls G v a t) (le_refl (missing m)) (failed_and
    (failed_and (rare_path hm hl) (failed_and (rare_path hm hr) (rare_path hm hf)))
    (failed_and (rare_triangle hm l)
      (failed_and (rare_triangle hm i) (rare_triangle hm j))))

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
