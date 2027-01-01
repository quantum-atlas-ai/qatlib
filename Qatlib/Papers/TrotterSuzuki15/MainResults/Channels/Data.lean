/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Profile
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed physical representation and the finite Lie criterion
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- Data fixed once for all inputs. Every pulse group, the
Lie table, the domains, the closures and the target evolution
are independent of the channel later selected by the state. -/
def Fixed :=
  DenseRange embed ∧ Function.Injective embed ∧
  LinearIndependent ℝ generator ∧
  (∀ i, Presents (generator i) (physical i) ∧ SkewAdjoint (physical i)) ∧
  (∀ i j, generator i * generator j - generator j * generator i =
    ∑ k, rows i j k • generator k) ∧
  (∀ i j, closure (bracketGraph i j) = {p : Space × Space | p.2 = answer i j p.1}) ∧
  Trajectory.rowMax rows = 1 ∧ generator 0 + generator 1 = total ∧
  Presents (generator 0 + generator 1) evolution ∧ SkewAdjoint evolution ∧
  closure smallGraph = totalGraph ∧ closure commonGraph = totalGraph

/-- All fixed data are realized by a single physical problem. -/
theorem fixed : Fixed :=
  ⟨dense,embed_injective,real_basis,realized,bracket_eq,closed_brackets,Wall.beta,sum_eq,
    target_data.1,target_data.2,physical_sum⟩

/-- All selected inputs are normalized and stay in the same dense
algebraic domain at every time. Both measurement ranges and all
higher commutator maxima are attained on these very trajectories. -/
theorem trajectory (n : ℕ) :
    ‖state n‖ = 1 ∧ (∀ t : ℝ, evolution t (state n) = embed (path n t)) ∧
      (∀ m : ℕ, 0 < m → IsGreatest (measured n m) (heightAt n m)) ∧
      (∀ s : ℝ, ‖embed (nested 1 [0] (path n s))‖ = 1) ∧
      (∀ k : ℕ, 2 ≤ k → IsGreatest (measuredBrackets n k) 0) :=
  ⟨unit _,on_path _,fun _ => attained _,first_nonzero _,fun _ => bracket_zero _⟩

/-- The resolution tends to infinity as the chosen input
channel moves out along the fixed orthogonal family. -/
theorem large_resolution : Tendsto resolution atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

/-- The abstract numerical criterion is exactly zero while the
required number of signed factors becomes unbounded. -/
theorem fixed_criterion (hp : 0 < p) (r : ℕ) :
    Fixed ∧ ∀ᶠ n : ℕ in atTop, ‖state n‖ = 1 ∧
      Converges (2*p) (Wall.size p) r clock (profile n) ∧
      Trajectory.budget (2*p) (Wall.size p) r clock (profile n) = 0 ∧
      ∀ xs : List (Gate Space), (∀ G ∈ xs, Legal G) → xs.length ≤ r*Wall.size p →
        ∀ c : ℂ, ‖c‖ = 1 →
          1/16 < ‖c • evolution clock (state n) - product xs (state n)‖ := by
  refine ⟨fixed,?_⟩
  have hu := large_resolution.eventually (eventually_gt_atTop (8*((r*Wall.size p:ℕ):ℝ)))
  filter_upwards [hu] with n hn
  obtain ⟨hc,hb⟩ := series_test n p r hp
  refine ⟨unit _,hc,hb,fun xs hw hl c hc => lt_of_not_ge (fun he => ?_)⟩
  have hh : (xs.length:ℝ) ≤ ((r*Wall.size p:ℕ):ℝ) := by exact_mod_cast hl
  have hp' : resolution n ≤ resolution n^4 := by
    simpa using pow_le_pow_right₀ (resolution_ge n) (by decide : 1 ≤ 4)
  linarith only [lower n xs hw hc he,hh,hp',hn]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
