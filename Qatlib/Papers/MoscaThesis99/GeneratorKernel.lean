/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Group order from the kernel of generator evaluation

[Mosca1999Thesis], Section 2.8.3, Algorithm 36 and the proof of Theorem 37
([thesis](https://www2.karlin.mff.cuni.cz/~holub/soubory/moscathesis.pdf)).
We use additive notation for the finite abelian group. A common multiple of the
generator orders gives a map from exponent residues onto the group. Its fibers
are the cosets of the kernel. The kernel order then determines the group order.
The order-finding and hidden-subgroup subroutines supply data to this algebraic
part of the algorithm.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.MoscaThesis99

variable {G : Type*} [AddCommGroup G] {count modulus : ℕ}

/-- If the given elements generate the group, a common multiple of their orders
annihilates every group element. -/
theorem annihilates_of_generator_orders (generators : Fin count → G)
    (hspan : AddSubgroup.closure (Set.range generators) = ⊤)
    (horders : ∀ i, addOrderOf (generators i) ∣ modulus) :
    ∀ x : G, modulus • x = 0 := by
  let scale : G →+ G :=
    { toFun := fun x => modulus • x
      map_zero' := nsmul_zero _
      map_add' := fun x y => nsmul_add x y _ }
  have hclosure : AddSubgroup.closure (Set.range generators) ≤ scale.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (horders i)
  intro x
  change scale x = 0
  exact hclosure (show x ∈ AddSubgroup.closure (Set.range generators) by rw [hspan]; trivial)

/-- The largest prime power is a common multiple of all generator orders in
the prime-power case of Algorithm 36. -/
theorem generator_prime_power_orders_divide (generators : Fin count → G)
    (prime largest : ℕ) (exponent : Fin count → ℕ)
    (horders : ∀ i, addOrderOf (generators i) = prime ^ exponent i)
    (hmax : ∀ i, exponent i ≤ largest) :
    ∀ i, addOrderOf (generators i) ∣ prime ^ largest := by
  intro i
  rw [horders i]
  exact pow_dvd_pow prime (hmax i)

/-- The generator-evaluation homomorphism from the residue exponent registers. -/
noncomputable def generatorEvaluation (generators : Fin count → G)
    (hann : ∀ x : G, modulus • x = 0) : (Fin count → ZMod modulus) →+ G :=
  letI : Module (ZMod modulus) G := AddCommGroup.zmodModule hann
  { toFun := fun x => ∑ i, x i • generators i
    map_zero' := by simp
    map_add' := fun x y => by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib] }

/-- The register with coefficient one at a single position evaluates to that generator. -/
theorem generator_evaluation_basis (generators : Fin count → G)
    (hann : ∀ x : G, modulus • x = 0) (i : Fin count) :
    generatorEvaluation generators hann (fun j => if j = i then 1 else 0) = generators i := by
  let residueModule : Module (ZMod modulus) G := AddCommGroup.zmodModule hann
  change (∑ j : Fin count, (if j = i then (1 : ZMod modulus) else 0) • generators j) = _
  simp [ite_smul]

/-- Generator evaluation is onto the group whenever the listed elements generate it. -/
theorem generator_evaluation_surjective (generators : Fin count → G)
    (hann : ∀ x : G, modulus • x = 0)
    (hspan : AddSubgroup.closure (Set.range generators) = ⊤) :
    Function.Surjective (generatorEvaluation generators hann) := by
  have hclosure : AddSubgroup.closure (Set.range generators) ≤
      (generatorEvaluation generators hann).range := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨fun j => if j = i then 1 else 0, generator_evaluation_basis generators hann i⟩
  exact AddMonoidHom.range_eq_top.mp (top_unique (hspan ▸ hclosure))

/-- A residue offset preserves an evaluation exactly when it belongs to the hidden kernel. -/
theorem generator_evaluation_offset_iff (generators : Fin count → G)
    (hann : ∀ x : G, modulus • x = 0) (x offset : Fin count → ZMod modulus) :
    generatorEvaluation generators hann (x + offset) = generatorEvaluation generators hann x ↔
      offset ∈ (generatorEvaluation generators hann).ker := by
  simp [map_add]

/-- The first isomorphism theorem identifies the quotient in Algorithm 36 with the group. -/
noncomputable def generatorQuotientEquiv (generators : Fin count → G)
    (hann : ∀ x : G, modulus • x = 0)
    (hspan : AddSubgroup.closure (Set.range generators) = ⊤) :
    (Fin count → ZMod modulus) ⧸ (generatorEvaluation generators hann).ker ≃+ G :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ (generator_evaluation_surjective generators hann hspan)

/-- A common positive generator-order multiple and the recovered kernel order determine
the group order by an exact quotient of cardinalities. -/
theorem group_order_from_generator_kernel [NeZero modulus] (generators : Fin count → G)
    (hspan : AddSubgroup.closure (Set.range generators) = ⊤)
    (horders : ∀ i, addOrderOf (generators i) ∣ modulus) :
    let hann := annihilates_of_generator_orders generators hspan horders
    Nat.card G = modulus ^ count / Nat.card (generatorEvaluation generators hann).ker := by
  let hann := annihilates_of_generator_orders generators hspan horders
  let kernel := (generatorEvaluation generators hann).ker
  have hquot := Nat.card_congr (generatorQuotientEquiv generators hann hspan).toEquiv
  have hdomain : Nat.card (Fin count → ZMod modulus) = modulus ^ count := by
    rw [Nat.card_eq_fintype_card]
    simp
  have h := kernel.index_mul_card
  rw [AddSubgroup.index_eq_card, hquot, hdomain] at h
  change Nat.card G = modulus ^ count / Nat.card kernel
  rw [← h, Nat.mul_div_cancel _ Nat.card_pos]


/-- Scan the residue register once, recording exactly the exponents whose evaluation is zero
and charging one group-evaluation call for each residue vector. -/
noncomputable def scanGeneratorKernel [NeZero modulus] (generators : Fin count → G)
    (hann : ∀ x : G, modulus • x = 0) : Finset (Fin count → ZMod modulus) × ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin count → ZMod modulus)).filter
    (fun x => generatorEvaluation generators hann x = 0),
    (Finset.univ : Finset (Fin count → ZMod modulus)).card)

/-- The finite verification scan classifies every residue exactly, recovers the kernel
cardinality, and computes the group order within one evaluation per residue vector.
This is an exhaustive verifier for the algebraic output of Algorithm 36. -/
theorem scan_generator_kernel_correct [NeZero modulus] (generators : Fin count → G)
    (hspan : AddSubgroup.closure (Set.range generators) = ⊤)
    (horders : ∀ i, addOrderOf (generators i) ∣ modulus) :
    let hann := annihilates_of_generator_orders generators hspan horders
    let scan := scanGeneratorKernel generators hann
    (∀ x, x ∈ scan.1 ↔ x ∈ (generatorEvaluation generators hann).ker) ∧
      Nat.card (generatorEvaluation generators hann).ker = scan.1.card ∧
      Nat.card G = modulus ^ count / scan.1.card ∧ scan.2 = modulus ^ count := by
  classical
  let hann := annihilates_of_generator_orders generators hspan horders
  let kernel := (generatorEvaluation generators hann).ker
  change (∀ x, x ∈ (scanGeneratorKernel generators hann).1 ↔ x ∈ kernel) ∧
      Nat.card kernel = (scanGeneratorKernel generators hann).1.card ∧
      Nat.card G = modulus ^ count / (scanGeneratorKernel generators hann).1.card ∧
      (scanGeneratorKernel generators hann).2 = modulus ^ count
  have hmem (x : Fin count → ZMod modulus) :
      x ∈ (scanGeneratorKernel generators hann).1 ↔ x ∈ kernel := by
    simp [scanGeneratorKernel, kernel, AddMonoidHom.mem_ker]
  have hset : (scanGeneratorKernel generators hann).1 = Finset.univ.filter (· ∈ kernel) := by
    ext x
    simpa using hmem x
  have hcard : Nat.card kernel = (scanGeneratorKernel generators hann).1.card := by
    rw [hset, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨hmem, hcard, ?_, ?_⟩
  · rw [← hcard]
    exact group_order_from_generator_kernel generators hspan horders
  · simp [scanGeneratorKernel]

/-- A cyclic presentation of the recovered quotient transfers to the original group.
Both the cyclic factors and the quotient presentation can be supplied independently
of the implementation of the hidden-subgroup and integer-matrix subroutines. -/
noncomputable def decompositionOfGeneratorQuotient (generators : Fin count → G)
    (hann : ∀ x : G, modulus • x = 0)
    (hspan : AddSubgroup.closure (Set.range generators) = ⊤)
    {factors : ℕ} {period : Fin factors → ℕ}
    (presentation : (∀ i, ZMod (period i)) ≃+
      ((Fin count → ZMod modulus) ⧸ (generatorEvaluation generators hann).ker)) :
    (∀ i, ZMod (period i)) ≃+ G :=
  presentation.trans (generatorQuotientEquiv generators hann hspan)

/-- If a cyclic quotient presentation provides representatives for its basis elements,
the induced group decomposition sends each basis element to the evaluation of that
representative, which is the last step of Algorithm 36. -/
theorem decomposition_generator_readout (generators : Fin count → G)
    (hann : ∀ x : G, modulus • x = 0)
    (hspan : AddSubgroup.closure (Set.range generators) = ⊤)
    {factors : ℕ} {period : Fin factors → ℕ}
    (presentation : (∀ i, ZMod (period i)) ≃+
      ((Fin count → ZMod modulus) ⧸ (generatorEvaluation generators hann).ker))
    (basis : Fin factors → (∀ i, ZMod (period i)))
    (representative : Fin factors → Fin count → ZMod modulus)
    (hrep : ∀ i, presentation (basis i) = QuotientAddGroup.mk (representative i)) :
    ∀ i, decompositionOfGeneratorQuotient generators hann hspan presentation (basis i) =
      generatorEvaluation generators hann (representative i) := by
  intro i
  simp only [decompositionOfGeneratorQuotient, AddEquiv.trans_apply, hrep i]
  rfl



/-- The exponent kernel reconstructed by intersecting the kernels of the measured
additive characters. This is the finite readout of the orthogonality constraints. -/
def sampledKernel {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B]
    {ι : Type*} {s : ℕ} (character : ι → A →+ B) (samples : Fin s → ι) : AddSubgroup A :=
  ⨅ i, (character (samples i)).ker

open scoped Classical in
/-- Under independent character draws, the mass of an incorrect recovered kernel
is at most the register size times the per-residue miss bound to the power s.
For all other trajectories the kernel and the resulting group order are exact,
using one character-observation slot per draw. The source sampling law enters
through vanishing on the kernel and the single-observation miss bound. -/
theorem sampled_generator_kernel_readout [NeZero modulus] {B ι : Type*}
    [AddCommGroup B] [Fintype ι] (generators : Fin count → G)
    (hspan : AddSubgroup.closure (Set.range generators) = ⊤)
    (horders : ∀ i, addOrderOf (generators i) ∣ modulus)
    (character : ι → (Fin count → ZMod modulus) →+ B)
    (weight : ι → ℝ) (hweight : ∀ j, 0 ≤ weight j) (hnorm : ∑ j, weight j = 1)
    (miss : ℝ) (hmiss₀ : 0 ≤ miss) (s : ℕ)
    (hvanish : ∀ j x,
      generatorEvaluation generators (annihilates_of_generator_orders generators hspan horders) x =
        0 → character j x = 0)
    (hmiss : ∀ x,
      generatorEvaluation generators (annihilates_of_generator_orders generators hspan horders) x ≠
        0 → (∑ j ∈ Finset.univ.filter (fun j => character j x = 0), weight j) ≤ miss) :
    let hann := annihilates_of_generator_orders generators hspan horders
    let kernel := (generatorEvaluation generators hann).ker
    let good := (Finset.univ : Finset (Fin s → ι)).filter
      (fun samples => sampledKernel character samples = kernel)
    1 - (modulus ^ count : ℝ) * miss ^ s ≤ ∑ samples ∈ good, ∏ i, weight (samples i) ∧
      (∀ samples ∈ good,
        Nat.card G = modulus ^ count / Nat.card (sampledKernel character samples)) ∧
      Fintype.card (Fin s) = s := by
  classical
  let hann := annihilates_of_generator_orders generators hspan horders
  let kernel := (generatorEvaluation generators hann).ker
  let mass (samples : Fin s → ι) : ℝ := ∏ i, weight (samples i)
  let good := (Finset.univ : Finset (Fin s → ι)).filter
    (fun samples => sampledKernel character samples = kernel)
  let other := (Finset.univ : Finset (Fin count → ZMod modulus)).filter (· ∉ kernel)
  let misses (x : Fin count → ZMod modulus) :=
    Fintype.piFinset (fun _ : Fin s => Finset.univ.filter (fun j => character j x = 0))
  have hsubset (samples : Fin s → ι) : kernel ≤ sampledKernel character samples := by
    intro x hx
    exact AddSubgroup.mem_iInf.mpr (fun i => hvanish (samples i) x hx)
  have hwitness (samples : Fin s → ι) (hbad : sampledKernel character samples ≠ kernel) :
      ∃ x ∈ other, samples ∈ misses x := by
    have hnle : ¬sampledKernel character samples ≤ kernel := fun h =>
      hbad (le_antisymm h (hsubset samples))
    change ¬ (∀ x : Fin count → ZMod modulus,
      x ∈ sampledKernel character samples → x ∈ kernel) at hnle
    push Not at hnle
    obtain ⟨x, hx, hnot⟩ := hnle
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, ?_⟩
    exact Fintype.mem_piFinset.mpr (fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, AddSubgroup.mem_iInf.mp hx i⟩)
  have htotal : (∑ samples : Fin s → ι, mass samples) = 1 := by
    dsimp only [mass]
    rw [← Fintype.sum_pow, hnorm, one_pow]
  have hlocal (x : Fin count → ZMod modulus) (hx : x ∈ other) :
      (∑ samples ∈ misses x, mass samples) ≤ miss ^ s := by
    dsimp only [misses, mass]
    rw [← Finset.sum_pow']
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => hweight j))
      (hmiss x (Finset.mem_filter.mp hx).2) s
  have hmass (samples : Fin s → ι) : 0 ≤ mass samples :=
    Finset.prod_nonneg (fun i _ => hweight (samples i))
  have hfailure :
      (∑ samples ∈ Finset.univ.filter (fun t => sampledKernel character t ≠ kernel),
        mass samples) ≤ (modulus ^ count : ℝ) * miss ^ s := by
    calc
      _ ≤ ∑ samples : Fin s → ι, ∑ x ∈ other, if samples ∈ misses x then mass samples else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro samples _
        split_ifs with hbad
        · obtain ⟨x, hx, hmisses⟩ := hwitness samples hbad
          calc
            mass samples = (if samples ∈ misses x then mass samples else 0) := by
              rw [ite_eq_left hmisses]
            _ ≤ _ := Finset.single_le_sum
              (f := fun y => if samples ∈ misses y then mass samples else 0)
              (fun _ _ => by split <;> first | exact hmass samples | exact le_rfl) hx
        · exact Finset.sum_nonneg (fun _ _ => by split <;> first | exact hmass samples | exact le_rfl)
      _ = ∑ x ∈ other, ∑ samples ∈ misses x, mass samples := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_filter]
        congr 1
        ext samples
        simp
      _ ≤ ∑ _x ∈ other, miss ^ s := Finset.sum_le_sum hlocal
      _ = (other.card : ℝ) * miss ^ s := by simp
      _ ≤ _ := by
        have hcard : other.card ≤ modulus ^ count := by
          simpa [other] using Finset.card_filter_le
            (s := (Finset.univ : Finset (Fin count → ZMod modulus))) (· ∉ kernel)
        have hcardR : (other.card : ℝ) ≤ (modulus ^ count : ℝ) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (pow_nonneg hmiss₀ _)
  change 1 - (modulus ^ count : ℝ) * miss ^ s ≤ ∑ samples ∈ good, mass samples ∧ _ ∧ _
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin s → ι)))
    (fun samples => sampledKernel character samples = kernel) mass
  rw [htotal] at hsplit
  refine ⟨?_, ?_, Fintype.card_fin _⟩
  · change (∑ samples ∈ good, mass samples) + _ = 1 at hsplit
    linarith only [hsplit, hfailure]
  · intro samples hgood
    rw [(Finset.mem_filter.mp hgood).2]
    exact group_order_from_generator_kernel generators hspan horders

end Qatlib.Papers.MoscaThesis99
