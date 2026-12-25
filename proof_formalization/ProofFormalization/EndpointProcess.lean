import ProofFormalization.EndpointLoads
import ProofFormalization.MartingaleBounds
import Mathlib.Probability.Kernel.CondDistrib

namespace TailPacking.Endpoints

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- Independence turns the regular conditional distribution of a fresh mark
into its actual marginal law, even when the other argument stores the whole past. -/
theorem condExp_fresh_mark {Ω P : Type*} {full : MeasurableSpace Ω}
    {pastSpace : MeasurableSpace P} (prob : Measure Ω) [IsProbabilityMeasure prob]
    (past : Ω → P) (mark : Ω → ℝ) (law : Measure ℝ) [IsProbabilityMeasure law]
    (hpast : Measurable past) (hmark : Measurable mark)
    (hindep : IndepFun past mark prob) (hlaw : prob.map mark = law)
    (f : P × ℝ → ℝ) (hf : Measurable f)
    (hfi : Integrable (fun ω => f (past ω, mark ω)) prob) :
    prob[fun ω => f (past ω, mark ω) | pastSpace.comap past] =ᵐ[prob]
      fun ω => ∫ θ, f (past ω, θ) ∂law := by
  have hprod : prob.map (fun ω => (past ω, mark ω)) =
      (prob.map past).prod law := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hpast.aemeasurable hmark.aemeasurable).mp hindep
  have hk : condDistrib mark past prob =ᵐ[prob.map past] Kernel.const P law :=
    condDistrib_ae_eq_of_measure_eq_compProd past hmark.aemeasurable (by
      rw [Measure.compProd_const]
      exact hprod)
  have hkp := ae_of_ae_map hpast.aemeasurable hk
  have hc := condExp_prod_ae_eq_integral_condDistrib hpast hmark.aemeasurable
    hf.stronglyMeasurable hfi
  filter_upwards [hc, hkp] with ω hc hk
  rw [hc, hk]
  rfl

/-- The same fresh-mark formula conditioned on an arbitrary past sigma-algebra. -/
theorem condExp_fresh_mark_of_indep {Ω : Type*} {full : MeasurableSpace Ω}
    (prob : Measure Ω) [IsProbabilityMeasure prob] (past : MeasurableSpace Ω) (hm : past ≤ full)
    (mark : Ω → ℝ) (law : Measure ℝ) [IsProbabilityMeasure law]
    (hmark : Measurable[full] mark) (hindep : Indep past ((borel ℝ).comap mark) prob)
    (hlaw : @Measure.map Ω ℝ full (borel ℝ) mark prob = law) (f : Ω × ℝ → ℝ)
    (hf : @Measurable (Ω × ℝ) ℝ (past.prod (borel ℝ)) (borel ℝ) f)
    (hfi : Integrable (fun ω => f (ω, mark ω)) prob) :
    prob[fun ω => f (ω, mark ω) | past] =ᵐ[prob] fun ω => ∫ θ, f (ω, θ) ∂law := by
  letI : MeasurableSpace Ω := full
  have hpast : @Measurable Ω Ω full past id := by
    intro E hE
    exact hm E hE
  have hi : @IndepFun Ω Ω ℝ full past (borel ℝ) id mark prob := by
    apply (@IndepFun_iff_Indep Ω Ω ℝ full past (borel ℝ) id mark prob).mpr
    simpa only [MeasurableSpace.comap_id] using hindep
  have h := condExp_fresh_mark (pastSpace := past) prob id mark law hpast hmark hi hlaw f hf hfi
  simpa only [MeasurableSpace.comap_id, id_eq] using h

theorem ae_splitLaw_mem : ∀ᵐ θ ∂splitLaw, θ ∈ Icc (1 / 3 : ℝ) (2 / 5 : ℝ) := by
  rw [ae_iff]
  change splitLaw (Icc (1 / 3 : ℝ) (2 / 5 : ℝ))ᶜ = 0
  simp [splitLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc.compl]

/-- Measurability in both the past parameters and the fresh mark. -/
theorem measurable_endpointLoad_parameters {Ω : Type*} {past : MeasurableSpace Ω}
    (N : ℕ) (H e : Ω → ℝ) (hH : Measurable H) (he : Measurable e) :
    Measurable (fun z : Ω × ℝ => endpointLoad N (H z.1) (e z.1) z.2) := by
  unfold endpointLoad
  exact ((Jobs.measurable_fractionalLoad N).comp
    ((hH.comp measurable_fst).prodMk (measurable_snd.mul (he.comp measurable_fst)))).add
    ((Jobs.measurable_fractionalLoad N).comp ((hH.comp measurable_fst).prodMk
      ((measurable_const.sub measurable_snd).mul (he.comp measurable_fst))))

/-- Freshness with respect to the entire past yields the actual conditional mean bound. -/
theorem eventually_fresh_endpoint_condMean :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {Ω : Type} {full : MeasurableSpace Ω},
      ∀ (prob : Measure Ω) [IsProbabilityMeasure prob] (past : MeasurableSpace Ω), past ≤ full →
      ∀ (H e mark : Ω → ℝ), Measurable[past] H → Measurable[past] e → Measurable[full] mark →
      Indep past ((borel ℝ).comap mark) prob → @Measure.map Ω ℝ full (borel ℝ) mark prob = splitLaw →
      (∀ ω, 0 ≤ H ω ∧ 0 < e ω ∧ (1 / 8 : ℝ) * (H ω) ^ (5 / 4 : ℝ) ≤ e ω) →
      Integrable (fun ω => endpointLoad N (H ω) (e ω) (mark ω)) prob ∧
      (prob[fun ω => endpointLoad N (H ω) (e ω) (mark ω) | past] ≤ᵐ[prob]
        fun ω => 21 * H ω) ∧
      (∀ᵐ ω ∂prob, endpointLoad N (H ω) (e ω) (mark ω) ∈
        Icc (0 : ℝ) (1920 * (N : ℝ) ^ (-(11 / 20 : ℝ)))) := by
  obtain ⟨N₁, hN₁⟩ := eventually_endpointLoad_mean_le
  obtain ⟨N₂, hN₂⟩ := eventually_endpointLoad_upper
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN Ω full prob hprob past hpast H e mark hH he hmark hindep hlaw hgeom
  letI : MeasurableSpace Ω := full
  have hmean := hN₁ N ((le_max_left _ _).trans hN)
  have hupper := hN₂ N ((le_max_right _ _).trans hN)
  have hmarkmem : ∀ᵐ ω ∂prob, mark ω ∈ Icc (1 / 3 : ℝ) (2 / 5 : ℝ) :=
    ae_of_ae_map hmark.aemeasurable (by rw [hlaw]; exact ae_splitLaw_mem)
  have hbound : ∀ᵐ ω ∂prob, endpointLoad N (H ω) (e ω) (mark ω) ∈
      Icc (0 : ℝ) (1920 * (N : ℝ) ^ (-(11 / 20 : ℝ))) := by
    filter_upwards [hmarkmem] with ω hω
    exact hupper (H ω) (hgeom ω).1 (e ω) (hgeom ω).2.2 (mark ω) hω
  have hmeas : Measurable (fun ω => endpointLoad N (H ω) (e ω) (mark ω)) :=
    (measurable_endpointLoad_parameters N H e (hH.mono hpast le_rfl) (he.mono hpast le_rfl)).comp
      (measurable_id.prodMk hmark)
  have hi : Integrable (fun ω => endpointLoad N (H ω) (e ω) (mark ω)) prob :=
    Integrable.of_mem_Icc 0 (1920 * (N : ℝ) ^ (-(11 / 20 : ℝ))) hmeas.aemeasurable hbound
  have hcond := condExp_fresh_mark_of_indep prob past hpast mark splitLaw hmark hindep hlaw
    (fun z : Ω × ℝ => endpointLoad N (H z.1) (e z.1) z.2)
    (measurable_endpointLoad_parameters N H e hH he) hi
  refine ⟨hi, ?_, hbound⟩
  filter_upwards [hcond] with ω hω
  rw [hω]
  exact (hmean (H ω) (hgeom ω).1 (e ω) (hgeom ω).2.1).2

/-- Finite adaptive endpoint cuts: the mean hypotheses are derived from actual fresh marks. -/
theorem eventually_adaptive_endpoint_upper_tail :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {Ω : Type} {full : MeasurableSpace Ω},
      ∀ (prob : Measure Ω) [IsProbabilityMeasure prob] (F : Filtration ℕ full),
      ∀ (H e mark : ℕ → Ω → ℝ) (time : ℕ) (budget u : ℝ), 0 ≤ budget → 0 < u →
      (∀ j < time, Measurable[F j] (H j)) →
      (∀ j < time, Measurable[F j] (e j)) →
      (∀ j < time, Measurable[F (j + 1)] (mark j)) →
      (∀ j < time, Indep (F j) ((borel ℝ).comap (mark j)) prob) →
      (∀ j < time, prob.map (mark j) = splitLaw) →
      (∀ j < time, ∀ ω, 0 ≤ H j ω ∧ 0 < e j ω ∧
        (1 / 8 : ℝ) * (H j ω) ^ (5 / 4 : ℝ) ≤ e j ω) →
      (∀ᵐ ω ∂prob, (∑ j ∈ Finset.range time, H j ω) ≤ budget) →
      prob.real {ω | 21 * budget + u ≤ ∑ j ∈ Finset.range time,
        endpointLoad N (H j ω) (e j ω) (mark j ω)} ≤
      Real.exp (-(u ^ 2 / (3840 * (21 * budget + u / 3))) * (N : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := eventually_fresh_endpoint_condMean
  refine ⟨max 1 N₁, ?_⟩
  intro N hN Ω full prob hprob F H e mark time budget u hbudget hu hH he hmark hindep hlaw hgeom hbudget
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let X : ℕ → Ω → ℝ := fun j ω => endpointLoad N (H j ω) (e j ω) (mark j ω)
  have hstep : ∀ j < time, Integrable (X j) prob ∧
      (prob[X j | F j] ≤ᵐ[prob] fun ω => 21 * H j ω) ∧
      (∀ᵐ ω ∂prob, X j ω ∈ Icc (0 : ℝ) (1920 * (N : ℝ) ^ (-(11 / 20 : ℝ)))) := by
    intro j hj
    exact hN₁ N ((le_max_right _ _).trans hN) prob (F j) (F.le j) (H j) (e j) (mark j)
      (hH j hj) (he j hj) ((hmark j hj).mono (F.le (j + 1)) le_rfl)
      (hindep j hj) (hlaw j hj) (hgeom j hj)
  have hadapted : ∀ j < time, Measurable[F (j + 1)] (X j) := by
    intro j hj
    have hHj := (hH j hj).mono (F.mono (Nat.le_succ j)) le_rfl
    have hej := (he j hj).mono (F.mono (Nat.le_succ j)) le_rfl
    exact (measurable_endpointLoad_parameters N (H j) (e j) hHj hej).comp
      (measurable_id.prodMk (hmark j hj))
  have hmeans : ∀ᵐ ω ∂prob, ∀ j : ℕ, j < time → (prob[X j | F j]) ω ≤ 21 * H j ω := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j < time
    · exact (hstep j hj).2.1.mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
  have hmeanbudget : ∀ᵐ ω ∂prob,
      (∑ j ∈ Finset.range time, (prob[X j | F j]) ω) ≤ 21 * budget := by
    filter_upwards [hmeans, hbudget] with ω hω hb
    calc
      _ ≤ ∑ j ∈ Finset.range time, 21 * H j ω :=
        Finset.sum_le_sum (fun j hj => hω j (Finset.mem_range.mp hj))
      _ = 21 * ∑ j ∈ Finset.range time, H j ω := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
  have htail := MartingaleBounds.predictable_mean_budget_upper_tail prob F X time hadapted
    (fun j hj => (hstep j hj).2.2) hmeanbudget
    (show 0 ≤ 1920 * (N : ℝ) ^ (-(11 / 20 : ℝ)) by positivity)
    (show 0 ≤ 21 * budget by positivity) hu
  have hp : (N : ℝ) ^ (-(11 / 20 : ℝ)) * (N : ℝ) ^ (11 / 20 : ℝ) = 1 := by
    rw [← Real.rpow_add hn0]; norm_num
  have hden : 0 < 21 * budget + u / 3 := by positivity
  have hpow : 0 < (N : ℝ) ^ (-(11 / 20 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have heq : -u ^ 2 / (2 * ((1920 * (N : ℝ) ^ (-(11 / 20 : ℝ))) * (21 * budget) +
      (1920 * (N : ℝ) ^ (-(11 / 20 : ℝ))) * u / 3)) =
      -(u ^ 2 / (3840 * (21 * budget + u / 3))) * (N : ℝ) ^ (11 / 20 : ℝ) := by
    apply (div_eq_iff (by positivity)).mpr
    have hh := congrArg (fun x : ℝ => -u ^ 2 * x) hp
    field_simp
    nlinarith
  rw [heq] at htail
  exact htail

end TailPacking.Endpoints
