module

public import Qatlib.Papers.ErikssonNPT26.ScalarKernel
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ErikssonNPT26

example : (23 : Int) - 3 * 8 = -1 :=
  lemma1_werner_trace_and_spectrum.2.2.2

example (p m : Int) (hp : 0 ≤ p) (hm : 0 ≤ m) (n : Nat) :
    0 ≤ (p + m) ^ n - (p - m) ^ n ∧ 0 ≤ (p + m) ^ n + (p - m) ^ n :=
  lemma4_tensor_power_nonneg p m hp hm n

example (s n u : Int) (h : u * u ≤ s * (n - s)) :
    (2 * s - n + 2 * u) * (2 * s - n + 2 * u) ≤ 2 * (n * n) :=
  lemma6_bell_fidelity_exact_algebraic_bound s n u h

run_cmd
  for target in #[``lemma1_werner_trace_and_spectrum,
    ``lemma2_local_choi_spectra,
    ``lemma2_map_c_on_u_identity,
    ``appendix_a_block_partition_4096,
    ``appendix_a_jminusq_exact_kernel_64,
    ``appendix_a_m_pi_invariants,
    ``lemma4_tensor_power_nonneg,
    ``lemma4_congruence_block_transform,
    ``sec4_not_completely_copositive,
    ``lemma5_step4_population_domination,
    ``lemma5_step5_rescaling_invariance,
    ``lemma5_step5_h_gt_g_branch,
    ``lemma5_step5_bernoulli_amplification,
    ``lemma6_am_gm_coherence_bound,
    ``lemma6_cauchy_schwarz_kraus_sum,
    ``lemma6_bell_fidelity_exact_algebraic_bound,
    ``lemma6_fidelity_strictly_below_061,
    ``corollary2_superactivation_nonconvexity] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"
