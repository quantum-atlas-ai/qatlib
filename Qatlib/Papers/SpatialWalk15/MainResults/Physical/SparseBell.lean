/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy separation for the actual Bell-state couplings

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


variable {l : Site m}

/-- The degree bounds suffice for the comparison of all revised
couplings, including the much larger factor at the center. -/
theorem Controls.star (h : Controls G v a t) (l : Site m) :
    Dominated (tunedStar G l (degree m)) (bulk G) := by
  rw [bulk_eq G h.1]
  exact star_dominated (degree_pos h.1) (h.degree_interval l).1

/-- A deterministic separation between the energies of Charlie and
either receiver, on the actual modified weighted graph. -/
theorem Controls.charlie_gap (h : Controls G v a t) (hf : Far G l i) :
    separation m ≤ |localEnergy (tunedStar G l (degree m)) (ket i) -
      localEnergy (tunedStar G l (degree m)) (ket l)| := by
  have hd := degree_pos h.1
  have hu := h.degree_interval l
  have hp : 0 < valence G l := by linarith [hu.1]
  rw [receiver_energy hd hf.1.symm hf.2.1,charlie_energy G l hd hp,add_sub_add_left_eq_sub]
  have hc : (3/2)/degree m ≤ 2/valence G l := by
    rw [div_le_div_iff₀ hd hp]
    linarith [hu.2]
  have hr : valence G i/degree m^2 ≤ (11/10)/degree m := by
    rw [sq,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr (h.degree_interval i).2) hd.le
  have hw : separation m ≤ (1/8)/degree m := by
    have he : 1/degree m = small m^16 := (small_pow m 16).symm
    rw [separation,div_right_comm (1:ℝ),he]
    exact div_le_div_of_nonneg_right (h.lower_power (by decide)) (by norm_num)
  refine le_trans ?_ (neg_le_abs _)
  rw [div_eq_mul_inv (3/2:ℝ)] at hc
  rw [div_eq_mul_inv (11/10:ℝ)] at hr
  rw [div_eq_mul_inv (1/8:ℝ)] at hw
  linarith [inv_pos.mpr hd]

/-- The three vertices are separated by more than three edges and
have no triangles at their roots. -/
def IsolatedTriple (G : Sample m) (l i j : Site m) :=
  (Far G l i ∧ Far G l j ∧ Far G i j) ∧
    TriangleFreeAt G l ∧ TriangleFreeAt G i ∧ TriangleFreeAt G j

/-- No choice of waiting time restores the Bell-state fidelity on this
event. Both receiver amplitudes are controlled without quotienting. -/
theorem Controls.bell (h : Controls G v a t) (hi : IsolatedTriple G l i j) (r : ℝ) :
    bellHit G l i j (degree m) r ≤ (2*leakage m)^2 := by
  have hd := degree_pos h.1
  have hh := star_hermitian G l (degree m)
  obtain ⟨⟨hl,hr,hf⟩,ht,hu,hv⟩ := hi
  obtain ⟨h₀,h₁,h₂⟩ := triple_local hh (star_support G l hd) ht hu hv hl hr hf
  have ho := hh.add (three_hermitian l i j)
  have hd' := h.star l
  have ha := h.local_mode hd' l h₀
  have hb := (h.local_mode hd' i h₁).detuned ha ho h.error_le (separation_pos h.1)
    (h.charlie_gap hl) (-r)
  have hc := (h.local_mode hd' j h₂).detuned ha ho h.error_le (separation_pos h.1)
    (h.charlie_gap hr) (-r)
  rw [bellHit,bellMatrix,reverse_clock]
  exact bell_upper hb hc

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
