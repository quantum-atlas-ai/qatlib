/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.FiniteData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite Lie obstruction to the commutator criterion
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}

variable {p r : ℕ}

/-- The uncompressed cost of one recursive block for two active
summands and the positive order parameter p. -/
def size (p : ℕ) := 4*5^(p-1)

/-- The measured sufficient condition in (4) holds at every
requested positive precision, but all words with the prescribed
number of factors fail once δ is sufficiently small. -/
theorem criterion_fails (hd : 0 < δ) (hb : δ ≤ 1) (hp : 0 < p) (r : ℕ)
    (hl : ((r*size p : ℕ):ℝ)*δ < 1/8) :
    let b := peak (initial hd hb)
    Presented hd hb ∧ Converges (2*p) (size p) r clock b ∧
      Trajectory.budget (2*p) (size p) r clock b = 0 ∧
      ∀ xs : List (Gate Ambient), (∀ G ∈ xs, Factor hd G) → xs.length ≤ r*size p →
        ∀ c : ℂ, ‖c‖ = 1 →
          1/16 < ‖c • target clock (inputState hd hb) - product xs (inputState hd hb)‖ := by
  obtain ⟨hs,he⟩ := cost_zero (initial hd hb) p (size p) r hp
  refine ⟨presented hd hb,hs,he,fun xs hw hu => impossible hd hb xs hw ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hd.le) hl

/-- Every fixed order and positive block count admits such an
instance. The algebra has dimension three, β=1, a norm-one
first bracket and zero higher brackets along the entire orbit. -/
theorem arbitrary_count (hp : 0 < p) (hr : 0 < r) :
    ∃ (δ : ℝ) (hd : 0 < δ) (hb : δ ≤ 1),
      let b := peak (initial hd hb)
      Presented hd hb ∧ Converges (2*p) (size p) r clock b ∧
        Trajectory.budget (2*p) (size p) r clock b = 0 ∧
        ∀ xs : List (Gate Ambient), (∀ G ∈ xs, Factor hd G) → xs.length ≤ r*size p →
          ∀ c : ℂ, ‖c‖ = 1 →
            1/16 < ‖c • target clock (inputState hd hb) - product xs (inputState hd hb)‖ := by
  let N := ((r*size p : ℕ):ℝ)
  have hn : 1 ≤ N := by
    have hp' : 0 < r*size p := by unfold size; positivity
    unfold N
    exact_mod_cast (show 1 ≤ r*size p from hp')
  let δ := 1/(16*N)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : δ ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith)
  refine ⟨δ,hd,hb,criterion_fails hd hb hp r ?_⟩
  change N * (1/(16*N)) < 1/8
  field_simp
  norm_num

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
