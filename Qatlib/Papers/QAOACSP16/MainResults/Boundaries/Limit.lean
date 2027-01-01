/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Products

@[expose] public section

/-!
# High probability for unbounded incidence degree in Corollary 7

Only the number of distinct terms must diverge. The constant in the
energy threshold depends on the fixed locality and magnitude bounds.
Input probability is distinguished from the conditional probability
over rounding coins and circuit measurements.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open RealWeights RealWeights.Grid Pauli MeasureTheory Filter Topology

variable {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
variable {m d : ℕ → ℕ} {k : ℕ} {a B : ℝ}

/-- The lower bound on the input probability tends to one uniformly
over all degree bounds. -/
theorem converges (k : ℕ) (B v : ℝ) (hg : Tendsto m atTop atTop) :
    Tendsto (fun n => 1 - risk k (m n) B v) atTop (𝓝 1) := by
  have hx : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hg
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (16:ℝ))).mul
      ((tendsto_const_nhds (x := loss k (Budget.normalized B v))).div_atTop hx))
  simpa only [risk,mul_zero,sub_zero] using hh

variable (H : ∀ n, Hamiltonian (V n) (m n))
    (M : ∀ n, Fin (m n) → Measure (Input B)) [∀ n i, IsProbabilityMeasure (M n i)]
    (ha : 0 < a) (hB : 0 < B) (ha' : ∀ n i, ∀ᵐ w ∂M n i, a ≤ |w.val|)
    (hc : ∀ n i, ∫ w, w.val ∂M n i = 0)
    (hw : ∀ n i, (sites ((H n).symbol i)).card ≤ k)
    (hd : ∀ n j, (Finset.univ.filter fun i => j ∈ sites ((H n).symbol i)).card ≤ d n)
    (hm : ∀ n, 0 < m n) (hd' : ∀ n, 0 < d n) (hg : Tendsto m atTop atTop)

include ha hB ha' hc hw hd hm hd' hg

/-- The original finite procedure succeeds on asymptotically all
Hamiltonians, uniformly in the choice of an accurate code. -/
theorem algorithm_high_probability :
    let v := Pauli.floor k a
    let N := fun n => Budget.cells (2*k) (d n) B v
    ∃ G : ∀ n, Set (Fin (m n) → Input B), (∀ n, MeasurableSet (G n)) ∧
      Tendsto (fun n => (Measure.pi (M n)).real (G n)) atTop (𝓝 1) ∧
      ∀ n, ∀ w ∈ G n, ∀ q : Fin (m n) → Code (N n) (bits (m n) (N n)),
        (∀ i, accurate (q i) (w i)) → 3/4 ≤ (H n).success k (d n) a B w q := by
  intro v N
  choose G hG hμ hq using fun n =>
    product_state (H n) (M n) ha hB (ha' n) (hc n) (hw n) (hd n) (hm n) (hd' n)
  exact ⟨G,hG,tendsto_of_tendsto_of_tendsto_of_le_of_le
    (converges (2*k) B v hg) tendsto_const_nhds hμ (fun _ => measureReal_le_one),hq⟩

/-- Corollary 7 on the true spectral minimum as the number of terms
diverges, without any growth restriction on the degree bound. -/
theorem high_probability :
    let c := Pauli.factor k a B / 2
    0 < c ∧ Tendsto (fun n =>
      (Measure.pi (M n)).real {w | ground ((H n).operator (fun i => (w i).val)) ≤
        -(c * m n / Real.sqrt (d n))}) atTop (𝓝 1) := by
  intro c
  refine ⟨half_pos (factor_pos k ha hB),?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (converges (2*k) B (Pauli.floor k a) hg)
    tendsto_const_nhds ?_ (fun _ => measureReal_le_one)
  intro n
  have h := (minimum (H n) (M n) ha hB (ha' n) (hc n) (hw n) (hd n) (hm n) (hd' n)).2
  simp only [(Hamiltonian.margin_eq k (d n) (m n) ha hB).2] at h
  exact h

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
