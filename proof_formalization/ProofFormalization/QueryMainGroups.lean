import ProofFormalization.SourceFreeze

namespace TailPacking.QueryMainGroups

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable
attribute [local irreducible] MainGroups.groupLoad MainGroups.positionLoad MainGroups.sampledHeight
local instance : MeasurableSpace (Finset ℕ) := ⊤
local instance : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩

abbrev Selection := (j : ℕ) → AdaptiveQueries.History j → Finset ℕ
abbrev Reference := (j : ℕ) → AdaptiveQueries.History j → ℝ
abbrev HeightKey := (j : ℕ) → AdaptiveQueries.History j → ℕ

/-- Nonempty groups use an actually issued first request for their height key. -/
def FirstHeightRequests (decision : QueryMachine.Decision) (members : Selection)
    (key : HeightKey) (time : ℕ) : Prop :=
  ∀ j < time, ∀ sample : AdaptiveQueries.Sample,
    (members j (AdaptiveQueries.history (QueryMachine.policy decision) j sample)).Nonempty →
      decision j (AdaptiveQueries.history (QueryMachine.policy decision) j sample) =
        some (key j (AdaptiveQueries.history (QueryMachine.policy decision) j sample)) ∧
      ¬ QueryMachine.cacheHit (AdaptiveQueries.history (QueryMachine.policy decision) j sample)
        (QueryMachine.businessKey (key j (AdaptiveQueries.history (QueryMachine.policy decision) j sample)))

def requestedGroupLoad (decision : QueryMachine.Decision) (members : Selection)
    (reference : Reference) (key : HeightKey) (N j : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  MainGroups.groupLoad N (members j (AdaptiveQueries.history (QueryMachine.policy decision) j sample))
    (reference j (AdaptiveQueries.history (QueryMachine.policy decision) j sample))
    (sample (QueryMachine.businessKey (key j (AdaptiveQueries.history (QueryMachine.policy decision) j sample))))

/-- Dummy and cached requests have empty groups; an actual nonempty group reads precisely nextMark. -/
theorem requestedGroupLoad_eq_nextMark (decision : QueryMachine.Decision) (members : Selection)
    (reference : Reference) (key : HeightKey) (time : ℕ)
    (hrequests : FirstHeightRequests decision members key time) (N j : ℕ) (hj : j < time)
    (sample : AdaptiveQueries.Sample) :
    requestedGroupLoad decision members reference key N j sample =
      MainGroups.groupLoad N (members j (AdaptiveQueries.history (QueryMachine.policy decision) j sample))
        (reference j (AdaptiveQueries.history (QueryMachine.policy decision) j sample))
        (AdaptiveQueries.nextMark (QueryMachine.policy decision) j sample) := by
  by_cases hempty : members j (AdaptiveQueries.history (QueryMachine.policy decision) j sample) = ∅
  · simp [requestedGroupLoad, hempty, MainGroups.groupLoad]
  · obtain ⟨hcommand, hmiss⟩ := hrequests j hj sample (Finset.nonempty_iff_ne_empty.mpr hempty)
    have hkey := QueryMachine.cache_miss_reads_business decision j sample _ hcommand hmiss
    simp only [requestedGroupLoad, AdaptiveQueries.nextMark, hkey]

/-- Direct compensation in the actual query filtration. The terminal comparison
positions may depend on future source outcomes; those outcomes are never added to the past. -/
theorem eventually_actual_query_main_tail (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ Z₀ : ℝ, ∀ N ≥ N₀,
      ∀ (decision : QueryMachine.Decision) (_hmeas : ∀ j, Measurable (decision j))
        (members : Selection) (reference : Reference) (key : HeightKey) (time : ℕ)
        (remaining : AdaptiveQueries.Sample → Finset ℕ),
      (∀ j, Measurable (members j)) → (∀ j, Measurable (reference j)) →
      FirstHeightRequests decision members key time →
      (∀ j < time, ∀ sample,
        Z₀ ≤ reference j (AdaptiveQueries.history (QueryMachine.policy decision) j sample) ∧
        (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ reference j (AdaptiveQueries.history (QueryMachine.policy decision) j sample) ∧
        reference j (AdaptiveQueries.history (QueryMachine.policy decision) j sample) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) ∧
        ∀ i ∈ members j (AdaptiveQueries.history (QueryMachine.policy decision) j sample),
          1 ≤ i ∧ reference j (AdaptiveQueries.history (QueryMachine.policy decision) j sample) ≤ (i : ℝ)) →
      (∀ sample, ∀ j < time,
        members j (AdaptiveQueries.history (QueryMachine.policy decision) j sample) ⊆ remaining sample) →
      (∀ sample, (↑(Finset.range time) : Set ℕ).PairwiseDisjoint
        (fun j => members j (AdaptiveQueries.history (QueryMachine.policy decision) j sample))) →
      (∀ sample, ∀ i ∈ remaining sample,
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      ∀ u : ℝ, 0 < u →
      AdaptiveQueries.sampleLaw.real {sample |
        (∑ i ∈ remaining sample, FixedPoolPrincipal.positionWeight N (1 / 1000) i) + u ≤
          ∑ j ∈ Finset.range time, requestedGroupLoad decision members reference key N j sample} ≤
      Real.exp (-(u ^ 2 / (256 * ((81 / 100 : ℝ) + u / 3))) * (N : ℝ) ^ (1 / 5 : ℝ)) := by
  obtain ⟨N₁, Z₀, hstep⟩ := MainGroups.eventually_fresh_group_condMean (1 / 1000) (by norm_num)
  obtain ⟨N₂, hweight⟩ := FixedPoolPrincipal.eventually_total_weight_le K hK
  refine ⟨max 1 (max N₁ N₂), Z₀, ?_⟩
  intro N hN decision hmeas members reference key time remaining hmembers hreference hrequests hgeom hsub hdisjoint henvelope u hu
  have hn1 : 1 ≤ N := by omega
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn₁ : N₁ ≤ N := by omega
  have hn₂ : N₂ ≤ N := by omega
  let policy := QueryMachine.policy decision
  have hp : ∀ j, Measurable (policy j) := QueryMachine.measurable_policy decision hmeas
  let F := AdaptiveQueries.historyFiltration policy hp
  let chosen := fun j sample => members j (AdaptiveQueries.history policy j sample)
  let z := fun j sample => reference j (AdaptiveQueries.history policy j sample)
  let X := fun j sample => MainGroups.groupLoad N (chosen j sample) (z j sample) (AdaptiveQueries.nextMark policy j sample)
  have hchosen (j : ℕ) : Measurable[F j] (chosen j) :=
    (hmembers j).comp (comap_measurable (AdaptiveQueries.history policy j))
  have hz (j : ℕ) : Measurable[F j] (z j) :=
    (hreference j).comp (comap_measurable (AdaptiveQueries.history policy j))
  have hsteps (j : ℕ) (hj : j < time) := hstep N hn₁ AdaptiveQueries.sampleLaw (F j) (F.le j)
    (chosen j) (z j) (AdaptiveQueries.nextMark policy j) (hchosen j) (hz j)
    (AdaptiveQueries.measurable_nextMark policy hp j)
    (AdaptiveQueries.nextMark_indep_historyInformation policy hp j (QueryMachine.policy_fresh decision j))
    (QueryMachine.policy_nextMark_law decision hmeas j) (hgeom j hj)
  have hadapted : ∀ j < time, Measurable[F (j + 1)] (X j) := by
    intro j _
    exact (MainGroups.measurable_groupLoad_parameters N (chosen j) (z j)
      ((hchosen j).mono (F.mono (Nat.le_succ j)) le_rfl)
      ((hz j).mono (F.mono (Nat.le_succ j)) le_rfl)).comp
      (measurable_id.prodMk (AdaptiveQueries.nextMark_adapted policy hp j))
  have hall : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ j < time,
      (AdaptiveQueries.sampleLaw[X j | F j]) sample ≤
        ∑ i ∈ chosen j sample, FixedPoolPrincipal.positionWeight N (1 / 1000) i := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j < time
    · exact (hsteps j hj).2.1.mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
  have hterminal : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      (∑ j ∈ Finset.range time, (AdaptiveQueries.sampleLaw[X j | F j]) sample) ≤
        ∑ i ∈ remaining sample, FixedPoolPrincipal.positionWeight N (1 / 1000) i := by
    filter_upwards [hall] with sample hs
    apply (Finset.sum_le_sum (fun j hj => hs j (Finset.mem_range.mp hj))).trans
    exact MainGroups.disjoint_groups_weight_budget time (fun j => chosen j sample) (remaining sample)
      (FixedPoolPrincipal.positionWeight N (1 / 1000))
      (fun i _ => FixedPoolPrincipal.positionWeight_nonneg N i _ (by norm_num))
      (hsub sample) (hdisjoint sample)
  have hbudget : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      (∑ j ∈ Finset.range time, (AdaptiveQueries.sampleLaw[X j | F j]) sample) ≤ (81 / 100 : ℝ) :=
    hterminal.mono (fun sample hs => hs.trans (hweight N hn₂ (remaining sample) (henvelope sample)))
  have ht := MartingaleBounds.predictable_mean_bernstein AdaptiveQueries.sampleLaw F X time hadapted
    (fun j hj => (hsteps j hj).2.2) hbudget
    (show 0 ≤ 128 * (N : ℝ) ^ (-(1 / 5 : ℝ)) by positivity) (by norm_num) hu
  have hsubae : {sample |
      (∑ i ∈ remaining sample, FixedPoolPrincipal.positionWeight N (1 / 1000) i) + u ≤
        ∑ j ∈ Finset.range time, requestedGroupLoad decision members reference key N j sample} ≤ᵐ[AdaptiveQueries.sampleLaw]
      {sample | u ≤ ∑ j ∈ Finset.range time, (X j sample - (AdaptiveQueries.sampleLaw[X j | F j]) sample)} := by
    filter_upwards [hterminal] with sample hs hfail
    have heq : (∑ j ∈ Finset.range time, requestedGroupLoad decision members reference key N j sample) =
        ∑ j ∈ Finset.range time, X j sample := by
      apply Finset.sum_congr rfl
      intro j hj
      exact requestedGroupLoad_eq_nextMark decision members reference key time hrequests N j (Finset.mem_range.mp hj) sample
    change (∑ i ∈ remaining sample, FixedPoolPrincipal.positionWeight N (1 / 1000) i) + u ≤
      ∑ j ∈ Finset.range time, requestedGroupLoad decision members reference key N j sample at hfail
    rw [heq] at hfail
    change u ≤ ∑ j ∈ Finset.range time, (X j sample - (AdaptiveQueries.sampleLaw[X j | F j]) sample)
    rw [Finset.sum_sub_distrib]
    linarith
  have hpowers : (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) ^ (1 / 5 : ℝ) = 1 := by
    rw [← Real.rpow_add hn0]
    norm_num
  have heq : -(u ^ 2) / (2 * ((128 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * (81 / 100 : ℝ) +
      (128 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * u / 3)) =
      -(u ^ 2 / (256 * ((81 / 100 : ℝ) + u / 3))) * (N : ℝ) ^ (1 / 5 : ℝ) := by
    apply (div_eq_iff (by positivity)).mpr
    have hh := congrArg (fun x : ℝ => -u ^ 2 * x) hpowers
    field_simp
    nlinarith
  rw [heq] at ht
  have hmeasure : AdaptiveQueries.sampleLaw.real {sample |
      (∑ i ∈ remaining sample, FixedPoolPrincipal.positionWeight N (1 / 1000) i) + u ≤
        ∑ j ∈ Finset.range time, requestedGroupLoad decision members reference key N j sample} ≤
      AdaptiveQueries.sampleLaw.real {sample | u ≤ ∑ j ∈ Finset.range time,
        (X j sample - (AdaptiveQueries.sampleLaw[X j | F j]) sample)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsubae)
  exact hmeasure.trans ht

end
end TailPacking.QueryMainGroups
