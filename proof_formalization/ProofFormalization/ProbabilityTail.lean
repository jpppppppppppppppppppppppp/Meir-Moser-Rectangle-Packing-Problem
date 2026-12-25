import Mathlib

/-!
# Summable failure bounds and the union bound

These are the analytic and measure-theoretic closing steps of Section 12.5.
No assertion is made here that the manuscript's packing failures satisfy the
required individual probability estimates.  The event bounds in the final
lemma are explicit hypotheses, rather than axioms or hidden assumptions.
-/

namespace TailPacking

open Filter Set MeasureTheory
open scoped Topology

noncomputable def decayKernel (a c : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-c * (n : ℝ) ^ a)

theorem decayKernel_pos (a c : ℝ) (n : ℕ) : 0 < decayKernel a c n :=
  Real.exp_pos _

/-- Every stretched exponential with positive exponent and rate is summable. -/
theorem summable_decayKernel (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Summable (decayKernel a c) := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 : ℝ) * decayKernel a c n)
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / a) c hc).comp hp
    have he : a * (2 / a) = 2 := by field_simp
    convert h using 1
    ext n
    dsimp only [Function.comp_apply, decayKernel]
    rw [← Real.rpow_mul (Nat.cast_nonneg n), he]
  apply (Real.summable_nat_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)).of_norm_bounded_eventually_nat
  filter_upwards [hlim.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hpow : 0 < (n : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hnreal _
  have hb : decayKernel a c n ≤ 1 / (n : ℝ) ^ (2 : ℝ) := by
    apply (le_div_iff₀ hpow).mpr
    simpa [mul_comm] using hn.le
  simpa only [Real.norm_eq_abs, abs_of_pos (decayKernel_pos a c n),
    Real.rpow_neg (Nat.cast_nonneg n), one_div] using hb

noncomputable def decayTail (a c : ℝ) (M : ℕ) : ℝ :=
  ∑' k : ℕ, decayKernel a c (M + k)

theorem summable_decayKernel_tail (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (M : ℕ) :
    Summable (fun k : ℕ => decayKernel a c (M + k)) := by
  simpa only [Nat.add_comm] using
    (summable_nat_add_iff M).mpr (summable_decayKernel a c ha hc)

/-- The tails tend to zero; the summability theorem above ensures they are genuine series tails. -/
theorem tendsto_decayTail_zero (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (decayTail a c) atTop (𝓝 0) := by
  have hs := summable_decayKernel a c ha hc
  have hid (M : ℕ) : decayTail a c M =
      (∑' k : ℕ, decayKernel a c k) - ∑ k ∈ Finset.range M, decayKernel a c k := by
    have h := hs.sum_add_tsum_nat_add M
    simp only [Nat.add_comm] at h
    unfold decayTail
    linarith
  have ht : Tendsto (fun _ : ℕ => ∑' k : ℕ, decayKernel a c k) atTop
      (𝓝 (∑' k : ℕ, decayKernel a c k)) := tendsto_const_nhds
  have h := ht.sub hs.hasSum.tendsto_sum_nat
  simpa only [← hid, sub_self] using h

theorem eventually_decayTail_lt (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, decayTail a c M < ε := by
  exact eventually_atTop.mp ((tendsto_decayTail_zero a c ha hc).eventually_lt_const hε)

/-- A real prefactor causes no difficulty when choosing the initial scale. -/
theorem eventually_scaled_decayTail_lt (a c C ε : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, C * decayTail a c M < ε := by
  have h : Tendsto (fun M : ℕ => C * decayTail a c M) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_decayTail_zero a c ha hc)
  exact eventually_atTop.mp (h.eventually_lt_const hε)

/-- The countable union bound supplies a sample outside all bad events.

No independence assumption and no measurability assumption on the individual
sets is needed: the outer-measure union bound suffices for this implication.
-/
theorem exists_outside_bad_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : ℕ → Set Ω)
    (hsmall : (∑' k : ℕ, μ (bad k)) < 1) :
    ∃ ω : Ω, ∀ k : ℕ, ω ∉ bad k := by
  have hlt : μ (⋃ k : ℕ, bad k) < 1 := (measure_iUnion_le bad).trans_lt hsmall
  by_contra! h
  have hall : (⋃ k : ℕ, bad k) = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨k, hk⟩ := h ω
    exact mem_iUnion.mpr ⟨k, hk⟩
  rw [hall, measure_univ] at hlt
  exact (lt_irrefl (1 : ENNReal)) hlt

/-- Pointwise stretched-exponential event bounds imply an avoiding sample,
provided the explicitly displayed total bound is less than one. -/
theorem exists_outside_bad_events_of_decay_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : ℕ → Set Ω)
    (a c C : ℝ) (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) (M : ℕ)
    (hbound : ∀ k : ℕ, μ (bad k) ≤ ENNReal.ofReal (C * decayKernel a c (M + k)))
    (hsmall : C * decayTail a c M < 1) :
    ∃ ω : Ω, ∀ k : ℕ, ω ∉ bad k := by
  apply exists_outside_bad_events μ bad
  have hsum : (∑' k : ℕ, ENNReal.ofReal (C * decayKernel a c (M + k))) =
      ENNReal.ofReal (C * decayTail a c M) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg hC (decayKernel_pos a c (M + k)).le)
      ((summable_decayKernel_tail a c ha hc M).mul_left C)]
    simp only [decayTail, tsum_mul_left]
  exact (ENNReal.tsum_le_tsum hbound).trans_lt
    (hsum.trans_lt (ENNReal.ofReal_lt_one.mpr hsmall))

/-- A single sufficiently late starting scale works for every family obeying
the displayed bounds.  Establishing those bounds for the packing algorithm
remains a separate mathematical obligation. -/
theorem eventually_exists_outside_bad_events_of_decay_bound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a c C : ℝ) (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ bad : ℕ → Set Ω,
      (∀ k : ℕ, μ (bad k) ≤ ENNReal.ofReal (C * decayKernel a c (M + k))) →
      ∃ ω : Ω, ∀ k : ℕ, ω ∉ bad k := by
  obtain ⟨M₀, hM₀⟩ := eventually_scaled_decayTail_lt a c C 1 ha hc zero_lt_one
  refine ⟨M₀, ?_⟩
  intro M hM bad hbound
  exact exists_outside_bad_events_of_decay_bound μ bad a c C ha hc hC M hbound (hM₀ M hM)

end TailPacking
