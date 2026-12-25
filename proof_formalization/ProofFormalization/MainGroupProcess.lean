import ProofFormalization.MainGroupLoads

namespace TailPacking.MainGroups

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

set_option maxHeartbeats 800000

attribute [local irreducible] groupLoad positionLoad sampledHeight

/-- Finite membership sets carry the ordinary discrete measurable structure. -/
local instance : MeasurableSpace (Finset ℕ) := ⊤
local instance : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩

theorem measurable_positionLoad_joint (N i : ℕ) :
    Measurable (fun z : ℝ × ℝ => positionLoad N i z.1 z.2) := by
  unfold positionLoad sampledHeight MainRows.markedHeight clippedMark markLength MainRows.heightMargin
  exact (Jobs.measurable_fractionalLoad N).comp (measurable_const.prodMk (by fun_prop))

theorem measurable_groupLoad_joint (N : ℕ) :
    Measurable (fun x : Finset ℕ × (ℝ × ℝ) => groupLoad N x.1 x.2.1 x.2.2) := by
  apply measurable_from_prod_countable_right
  intro members
  unfold groupLoad
  exact Finset.measurable_sum members (fun i _ => measurable_positionLoad_joint N i)

theorem measurable_groupLoad_parameters {Ω : Type*} {past : MeasurableSpace Ω}
    (N : ℕ) (members : Ω → Finset ℕ) (z : Ω → ℝ)
    (hmembers : Measurable members) (hz : Measurable z) :
    Measurable (fun x : Ω × ℝ => groupLoad N (members x.1) (z x.1) x.2) := by
  have hmap : Measurable (fun x : Ω × ℝ => (members x.1, (z x.1, x.2))) :=
    (hmembers.comp measurable_fst).prodMk ((hz.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_groupLoad_joint N).comp hmap

theorem ae_unitLaw_mem : ∀ᵐ v ∂unitLaw, v ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ v ∂unitLaw, v ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  exact h.mono (fun _ hv => ⟨hv.1, hv.2.le⟩)

/-- Conditional mean for an actually selected finite group and its fresh shared height mark. -/
theorem eventually_fresh_group_condMean (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ Z₀ : ℝ, ∀ N ≥ N₀, ∀ {Ω : Type} {full : MeasurableSpace Ω},
      ∀ (prob : Measure Ω) [IsProbabilityMeasure prob] (past : MeasurableSpace Ω), past ≤ full →
      ∀ (members : Ω → Finset ℕ) (z mark : Ω → ℝ),
      Measurable[past] members → Measurable[past] z → Measurable[full] mark →
      Indep past ((borel ℝ).comap mark) prob →
      @Measure.map Ω ℝ full (borel ℝ) mark prob = unitLaw →
      (∀ ω, Z₀ ≤ z ω ∧ (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ z ω ∧
        z ω ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) ∧
        ∀ i ∈ members ω, 1 ≤ i ∧ z ω ≤ (i : ℝ)) →
      Integrable (fun ω => groupLoad N (members ω) (z ω) (mark ω)) prob ∧
      (prob[fun ω => groupLoad N (members ω) (z ω) (mark ω) | past] ≤ᵐ[prob]
        fun ω => ∑ i ∈ members ω, (1 + ε) * (i : ℝ) ^ (1 / 4 : ℝ) /
          ((1 / 10 : ℝ) * (N : ℝ))) ∧
      (∀ᵐ ω ∂prob, groupLoad N (members ω) (z ω) (mark ω) ∈
        Icc (0 : ℝ) (128 * (N : ℝ) ^ (-(1 / 5 : ℝ)))) := by
  obtain ⟨N₁, Z₁, hmean⟩ := eventually_group_mean_upper ε hε
  obtain ⟨N₂, Z₂, hupper⟩ := eventually_group_upper
  refine ⟨max N₁ N₂, max Z₁ Z₂, ?_⟩
  intro N hN Ω full prob hprob past hpast members z mark hmembers hz hmark hindep hlaw hgeom
  letI : MeasurableSpace Ω := full
  have hmarkmem : ∀ᵐ ω ∂prob, mark ω ∈ Icc (0 : ℝ) 1 :=
    ae_of_ae_map hmark.aemeasurable (by rw [hlaw]; exact ae_unitLaw_mem)
  have hbound : ∀ᵐ ω ∂prob, groupLoad N (members ω) (z ω) (mark ω) ∈
      Icc (0 : ℝ) (128 * (N : ℝ) ^ (-(1 / 5 : ℝ))) := by
    filter_upwards [hmarkmem] with ω hω
    obtain ⟨hzlarge, hzlo, hzup, hmem⟩ := hgeom ω
    exact hupper N ((le_max_right _ _).trans hN) (z ω) ((le_max_right _ _).trans hzlarge)
      hzlo hzup (members ω) (fun i hi => ⟨(hmem i hi).1, hzlo.trans (hmem i hi).2⟩) (mark ω) hω
  have hmeas : Measurable (fun ω => groupLoad N (members ω) (z ω) (mark ω)) :=
    (measurable_groupLoad_parameters N members z (hmembers.mono hpast le_rfl) (hz.mono hpast le_rfl)).comp
      (measurable_id.prodMk hmark)
  have hi : Integrable (fun ω => groupLoad N (members ω) (z ω) (mark ω)) prob :=
    Integrable.of_mem_Icc 0 (128 * (N : ℝ) ^ (-(1 / 5 : ℝ))) hmeas.aemeasurable hbound
  have hcond := Endpoints.condExp_fresh_mark_of_indep prob past hpast mark unitLaw hmark hindep hlaw
    (fun x : Ω × ℝ => groupLoad N (members x.1) (z x.1) x.2)
    (measurable_groupLoad_parameters N members z hmembers hz) hi
  refine ⟨hi, ?_, hbound⟩
  filter_upwards [hcond] with ω hω
  rw [hω]
  exact (hmean N ((le_max_left _ _).trans hN) (z ω) ((le_max_left _ _).trans (hgeom ω).1)
    (members ω) (hgeom ω).2.2.2).2

/-- Non-repetition converts the sum of selected group weights into a deterministic position budget. -/
theorem disjoint_groups_weight_budget (time : ℕ) (groups : ℕ → Finset ℕ) (positions : Finset ℕ)
    (weight : ℕ → ℝ) (hweight : ∀ i ∈ positions, 0 ≤ weight i)
    (hsub : ∀ j < time, groups j ⊆ positions)
    (hdisjoint : (↑(Finset.range time) : Set ℕ).PairwiseDisjoint groups) :
    (∑ j ∈ Finset.range time, ∑ i ∈ groups j, weight i) ≤ ∑ i ∈ positions, weight i := by
  classical
  rw [← Finset.sum_biUnion hdisjoint]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨j, hj, hi⟩ := Finset.mem_biUnion.mp hi
    exact hsub j (Finset.mem_range.mp hj) hi
  · exact fun i hi _ => hweight i hi

/-- Adaptive main groups, with arbitrary past-dependent finite memberships and no repeated source.
The mean budget is obtained from the deterministic position envelope. -/
theorem eventually_adaptive_group_upper_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ Z₀ : ℝ, ∀ N ≥ N₀, ∀ {Ω : Type} {full : MeasurableSpace Ω},
      ∀ (prob : Measure Ω) [IsProbabilityMeasure prob] (F : Filtration ℕ full),
      ∀ (members : ℕ → Ω → Finset ℕ) (z mark : ℕ → Ω → ℝ)
        (time : ℕ) (positions : Finset ℕ) (budget u : ℝ), 0 ≤ budget → 0 < u →
      (∀ j < time, Measurable[F j] (members j)) →
      (∀ j < time, Measurable[F j] (z j)) →
      (∀ j < time, Measurable[F (j + 1)] (mark j)) →
      (∀ j < time, Indep (F j) ((borel ℝ).comap (mark j)) prob) →
      (∀ j < time, prob.map (mark j) = unitLaw) →
      (∀ j < time, ∀ ω, Z₀ ≤ z j ω ∧ (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ z j ω ∧
        z j ω ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) ∧
        ∀ i ∈ members j ω, 1 ≤ i ∧ z j ω ≤ (i : ℝ)) →
      (∀ ω, ∀ j < time, members j ω ⊆ positions) →
      (∀ ω, (↑(Finset.range time) : Set ℕ).PairwiseDisjoint (fun j => members j ω)) →
      ((∑ i ∈ positions, (1 + ε) * (i : ℝ) ^ (1 / 4 : ℝ) /
        ((1 / 10 : ℝ) * (N : ℝ))) ≤ budget) →
      prob.real {ω | budget + u ≤ ∑ j ∈ Finset.range time,
        groupLoad N (members j ω) (z j ω) (mark j ω)} ≤
      Real.exp (-(u ^ 2 / (256 * (budget + u / 3))) * (N : ℝ) ^ (1 / 5 : ℝ)) := by
  classical
  obtain ⟨N₁, Z₀, hN₁⟩ := eventually_fresh_group_condMean ε hε
  refine ⟨max 1 N₁, Z₀, ?_⟩
  intro N hN Ω full prob hprob F members z mark time positions budget u hbudget0 hu
    hmembers hz hmark hindep hlaw hgeom hsub hdisjoint hbudget
  have hn1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let X : ℕ → Ω → ℝ := fun j ω => groupLoad N (members j ω) (z j ω) (mark j ω)
  let weight : ℕ → ℝ := fun i => (1 + ε) * (i : ℝ) ^ (1 / 4 : ℝ) /
    ((1 / 10 : ℝ) * (N : ℝ))
  have hstep : ∀ j < time, Integrable (X j) prob ∧
      (prob[X j | F j] ≤ᵐ[prob] fun ω => ∑ i ∈ members j ω, weight i) ∧
      (∀ᵐ ω ∂prob, X j ω ∈ Icc (0 : ℝ) (128 * (N : ℝ) ^ (-(1 / 5 : ℝ)))) := by
    intro j hj
    exact hN₁ N ((le_max_right _ _).trans hN) prob (F j) (F.le j)
      (members j) (z j) (mark j) (hmembers j hj) (hz j hj)
      ((hmark j hj).mono (F.le (j + 1)) le_rfl) (hindep j hj) (hlaw j hj) (hgeom j hj)
  have hadapted : ∀ j < time, Measurable[F (j + 1)] (X j) := by
    intro j hj
    have hmj := (hmembers j hj).mono (F.mono (Nat.le_succ j)) le_rfl
    have hzj := (hz j hj).mono (F.mono (Nat.le_succ j)) le_rfl
    exact (measurable_groupLoad_parameters N (members j) (z j) hmj hzj).comp
      (measurable_id.prodMk (hmark j hj))
  have hmeans : ∀ᵐ ω ∂prob, ∀ j : ℕ, j < time →
      (prob[X j | F j]) ω ≤ ∑ i ∈ members j ω, weight i := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j < time
    · exact (hstep j hj).2.1.mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
  have hmeanbudget : ∀ᵐ ω ∂prob,
      (∑ j ∈ Finset.range time, (prob[X j | F j]) ω) ≤ budget := by
    filter_upwards [hmeans] with ω hω
    calc
      _ ≤ ∑ j ∈ Finset.range time, ∑ i ∈ members j ω, weight i :=
        Finset.sum_le_sum (fun j hj => hω j (Finset.mem_range.mp hj))
      _ ≤ ∑ i ∈ positions, weight i := disjoint_groups_weight_budget time
        (fun j => members j ω) positions weight (fun _ _ => by dsimp [weight]; positivity)
        (hsub ω) (hdisjoint ω)
      _ ≤ _ := hbudget
  have htail := MartingaleBounds.predictable_mean_budget_upper_tail prob F X time hadapted
    (fun j hj => (hstep j hj).2.2) hmeanbudget
    (show 0 ≤ 128 * (N : ℝ) ^ (-(1 / 5 : ℝ)) by positivity) hbudget0 hu
  have hp : (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) ^ (1 / 5 : ℝ) = 1 := by
    rw [← Real.rpow_add hn0]; norm_num
  have hden : 0 < budget + u / 3 := by positivity
  have hpow : 0 < (N : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have heq : -u ^ 2 / (2 * ((128 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * budget +
      (128 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * u / 3)) =
      -(u ^ 2 / (256 * (budget + u / 3))) * (N : ℝ) ^ (1 / 5 : ℝ) := by
    apply (div_eq_iff (by positivity)).mpr
    have hh := congrArg (fun x : ℝ => -u ^ 2 * x) hp
    field_simp
    nlinarith
  rw [heq] at htail
  exact htail

end TailPacking.MainGroups
