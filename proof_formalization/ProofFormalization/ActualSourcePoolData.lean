import ProofFormalization.PartialPoolSourceTail
import ProofFormalization.RuntimeBinCapacity

/-! A finite source pool constructed from literal registered records and selected
working bins. Global quotas are unchanged by the finite enumeration. -/
namespace TailPacking.ActualSourcePool

open Set PackingState Scheduling FixedPoolPrincipal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

/-- Include every registered job occupying a selected bin, including zero-output boundary jobs. -/
def sourceKeys (registry : Registry) (m : ℕ) (bins : Finset ℕ) : Finset PieceId :=
  registry.registered.filter (fun key => ∃ b ∈ bins, b ∈ Bins.completeBins m (registry.records key).height)

def jobKey (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (r : Fin (sourceKeys registry m bins).card) : PieceId :=
  ((sourceKeys registry m bins).equivFin.symm r).val

theorem jobKey_mem (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (r : Fin (sourceKeys registry m bins).card) : jobKey registry m bins r ∈ sourceKeys registry m bins :=
  ((sourceKeys registry m bins).equivFin.symm r).property

theorem jobKey_registered (registry : Registry) (m : ℕ) (bins : Finset ℕ)
    (r : Fin (sourceKeys registry m bins).card) : jobKey registry m bins r ∈ registry.registered :=
  (Finset.mem_filter.mp (jobKey_mem registry m bins r)).1

theorem jobKey_injective (registry : Registry) (m : ℕ) (bins : Finset ℕ) :
    Function.Injective (jobKey registry m bins) := by
  intro r s hrs
  exact (sourceKeys registry m bins).equivFin.symm.injective (Subtype.ext hrs)

def pool (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ) :
    Pool (sourceKeys registry m bins).card bins.card where
  initial := m
  initial_pos := hm
  width r := (registry.records (jobKey registry m bins r)).width
  scale r := 1 / (registry.records (jobKey registry m bins r)).height
  binIndex := bins.orderEmbOfFin rfl

@[simp] theorem pool_height (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (r : Fin (sourceKeys registry m bins).card) :
    jobHeight (pool registry m hm bins) r = (registry.records (jobKey registry m bins r)).height := by
  simp [jobHeight, pool]

theorem pool_quota_eq_actual (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ)
    (r : Fin (sourceKeys registry m bins).card) (b : Fin bins.card) (u : ℝ) :
    PartialPool.actualQuota (pool registry m hm bins) r b u =
      ActualJobAllocation.jobQuota m (registry.records (jobKey registry m bins r)) u
        (bins.orderEmbOfFin rfl b) :=
  PartialPool.actualQuota_eq_jobQuota (pool registry m hm bins) r b u _ rfl
    (pool_height registry m hm bins r).symm

/-- Every source of a selected actual bin is present in the enumerated global pool. -/
theorem mem_binPool_iff (registry : Registry) (m : ℕ) (bins : Finset ℕ) (b : ℕ)
    (hb : b ∈ bins) (key : PieceId) :
    key ∈ BinRevelation.pool registry m b ↔
      key ∈ sourceKeys registry m bins ∧ b ∈ Bins.completeBins m (registry.records key).height := by
  simp only [BinRevelation.pool, sourceKeys, Finset.mem_filter]
  constructor
  · rintro ⟨hkey, hbin⟩
    exact ⟨⟨hkey, b, hb, hbin⟩, hbin⟩
  · rintro ⟨⟨hkey, _⟩, hbin⟩
    exact ⟨hkey, hbin⟩

theorem sum_jobKey (registry : Registry) (m : ℕ) (bins : Finset ℕ) (f : PieceId → ℝ) :
    (∑ r, f (jobKey registry m bins r)) = ∑ key ∈ sourceKeys registry m bins, f key := by
  change (∑ r, (fun key : ↥(sourceKeys registry m bins) => f key.val)
    ((sourceKeys registry m bins).equivFin.symm r)) = _
  exact ((sourceKeys registry m bins).equivFin.symm.sum_comp
    (fun key : ↥(sourceKeys registry m bins) => f key.val)).trans (Finset.sum_attach _ _)

/-- The true global-pool input is bounded by the actual permanent reservation ledger. -/
theorem pool_input_le_registry (registry : Registry) (hjobs : registry.JobsOnly)
    (m : ℕ) (hm : 1 ≤ m) (bins : Finset ℕ) (N : ℕ) :
    (∑ r, Jobs.fractionalLoad N ((pool registry m hm bins).width r)
      (jobHeight (pool registry m hm bins) r)) ≤ registry.principalLoad N + registry.endpointLoad N := by
  simp only [pool_height]
  change (∑ r, Jobs.fractionalLoad N (registry.records (jobKey registry m bins r)).width
    (registry.records (jobKey registry m bins r)).height) ≤ _
  rw [sum_jobKey registry m bins (fun key => Jobs.fractionalLoad N (registry.records key).width
    (registry.records key).height), ← ConstructionRuntime.sum_fractionalLoad_eq registry hjobs N]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun key _ _ => Jobs.fractionalLoad_nonneg _ _ _)

/-- The actual business keys for all these quota variables and bin permutations. -/
def keys (registry : Registry) (m : ℕ) (bins : Finset ℕ) :
    Fin (sourceKeys registry m bins).card ⊕ Fin bins.card → ℕ
  | .inl r => RuntimeKeys.quota (jobKey registry m bins r)
  | .inr b => RuntimeKeys.permutation (bins.orderEmbOfFin rfl b)

theorem keys_injective (registry : Registry) (m : ℕ) (bins : Finset ℕ) :
    Function.Injective (keys registry m bins) := by
  intro left right heq
  cases left with
  | inl r =>
    cases right with
    | inl s => exact congrArg Sum.inl (jobKey_injective registry m bins (RuntimeKeys.quota_injective heq))
    | inr b => exact (RuntimeKeys.quota_ne_permutation _ _ heq).elim
  | inr b =>
    cases right with
    | inl r => exact (RuntimeKeys.quota_ne_permutation _ _ heq.symm).elim
    | inr c => exact congrArg Sum.inr ((bins.orderEmbOfFin rfl).injective (RuntimeKeys.permutation_injective heq))

/-- All non-geometric bookkeeping fields remain literal records. The geometric
conditions needed by the partial-pool probability theorem follow from actual
record validity, natural widths, and the explicitly checked source input loads. -/
theorem pool_valid_of_records (registry : Registry) (m : ℕ) (hm : 1 ≤ m) (bins comparison : Finset ℕ)
    (N : ℕ) (S₀ K : ℝ) (hjobs : registry.JobsOnly) (hvalid : registry.AllValid)
    (hnatural : registry.NaturalWidths)
    (hscale : ∀ key ∈ sourceKeys registry m bins, S₀ ≤ 1 / (registry.records key).height)
    (hinitial : ∀ key ∈ sourceKeys registry m bins, (m : ℝ) ≤ 1 / (registry.records key).height)
    (hsmall : ∀ key ∈ sourceKeys registry m bins, (registry.records key).height ≤ 1)
    (hpositive : PartialPool.CoversPositiveJobs (pool registry m hm bins) N)
    (hfull : ∀ key ∈ sourceKeys registry m bins,
      Windows.admissible (registry.records key).height ⊆ (↑comparison : Set ℕ))
    (hpositions : positions (pool registry m hm bins) ⊆ comparison)
    (hupper : ∀ i ∈ comparison, (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ))
    (hinput : ∀ i ∈ comparison, registry.principalLoad i ≤ (85 / 100 : ℝ) ∧
      registry.endpointLoad i ≤ (1 / 100 : ℝ))
    (henvelope : ∀ i ∈ positions (pool registry m hm bins),
      (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
      (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) :
    PartialPool.Valid (pool registry m hm bins) N S₀ 16 K comparison := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpositive, ?_, hpositions, hupper, ?_, henvelope⟩
  · exact fun r => hscale _ (jobKey_mem registry m bins r)
  · exact fun r => hinitial _ (jobKey_mem registry m bins r)
  · intro r
    exact (hvalid _ (jobKey_registered registry m bins r)).1.le.trans
      (hvalid _ (jobKey_registered registry m bins r)).2.1
  · intro r
    rw [pool_height]
    exact JobRecord.reserve_le_width_of_height_le_one
      (hvalid _ (jobKey_registered registry m bins r)) (hsmall _ (jobKey_mem registry m bins r))
  · intro r
    rw [pool_height]
    exact hnatural _ (jobKey_registered registry m bins r)
  · intro r
    change 1 ≤ Jobs.jobDemand _ _
    rw [pool_height]
    exact (hvalid _ (jobKey_registered registry m bins r)).2.2.1
  · intro r
    rw [pool_height]
    exact hfull _ (jobKey_mem registry m bins r)
  · intro i hi
    have h := pool_input_le_registry registry hjobs m hm bins i
    have hb := hinput i hi
    linarith

/-- In an actual run, all size, reserve, natural-width and demand assumptions
are automatic. Only the selected source region and its past input checks remain. -/
theorem eventually_run_pool_valid (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) (S₀ : ℝ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ horizon time sample,
      ∀ bins comparison : Finset ℕ, ∀ (N : ℕ) (K : ℝ),
      ∀ hm : 1 ≤ m,
      let registry := (ConstructionRuntime.run m horizon time sample).physical.registry
      PartialPool.CoversPositiveJobs (pool registry m hm bins) N →
      (∀ key ∈ sourceKeys registry m bins,
        Windows.admissible (registry.records key).height ⊆ (↑comparison : Set ℕ)) →
      positions (pool registry m hm bins) ⊆ comparison →
      (∀ i ∈ comparison, (i : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ)) →
      (∀ i ∈ comparison, registry.principalLoad i ≤ (85 / 100 : ℝ) ∧
        registry.endpointLoad i ≤ (1 / 100 : ℝ)) →
      (∀ i ∈ positions (pool registry m hm bins),
        (N : ℝ) ^ (4 / 5 : ℝ) - K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          K * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ)) →
      PartialPool.Valid (pool registry m hm bins) N S₀ 16 K comparison := by
  obtain ⟨b, hb, hinvariant⟩ := RuntimeGeometry.eventually_run_invariant a ha haUpper
  refine ⟨max b (max AutomaticJobCreation.threshold ⌈S₀⌉₊), hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time sample bins comparison N K hm1
  dsimp only
  intro hpositive hfull hpositions hupper hinput henvelope
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hauto : AutomaticJobCreation.threshold ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hceil : ⌈S₀⌉₊ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hSm : S₀ ≤ (m : ℝ) := (Nat.le_ceil S₀).trans (by exact_mod_cast hceil)
  obtain ⟨invariant⟩ := hinvariant m hbm horizon time sample
  have hnatural := ConstructionRuntime.run_naturalWidths m horizon time sample (fun j _ => by
    obtain ⟨previous⟩ := hinvariant m hbm horizon j sample
    exact previous.certificate.core.job_geometry)
  have hscales := ConstructionRuntime.run_registered_scale hauto horizon time sample
    invariant.certificate.core.valid_records invariant.frame.creation_early
  apply pool_valid_of_records _ m hm1 bins comparison N S₀ K
    invariant.certificate.core.jobs_only invariant.certificate.core.valid_records hnatural
  · intro key hkey
    exact hSm.trans (hscales key (Finset.mem_filter.mp hkey).1).2.2
  · intro key hkey
    exact (hscales key (Finset.mem_filter.mp hkey).1).2.2
  · intro key hkey
    exact (hscales key (Finset.mem_filter.mp hkey).1).2.1
  · exact hpositive
  · exact hfull
  · exact hpositions
  · exact hupper
  · exact hinput
  · exact henvelope

end
end TailPacking.ActualSourcePool
