import ProofFormalization.RuntimeInheritedData
import ProofFormalization.SourceRegionFreeze

/-! Actual positive inherited contributions belong to the concrete working
source pool, including when the row occurred before the physical freeze. -/
namespace TailPacking.RuntimeInherited

open Set PackingState Scheduling ConstructionRuntime RuntimeGeometry PrincipalLedger RuntimeMain
open ActualSourcePool
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

/-- A complete bin containing an actual positive member intersects the central
source interval, hence is one of the once-selected working bins. -/
theorem working_bin_of_positive_member {m : ℕ} (hm : 1 ≤ m) (N : ℕ)
    (job : JobRecord) (hjob : job.Valid) (labels : ℕ → IndexLabel) (key : PieceId)
    {index bin : ℕ} (hmember : index ∈ ActualJobAllocation.assignment labels m job key)
    (hbin : index ∈ LabelLedger.indices m bin)
    (hpositive : 0 < Jobs.fractionalLoad N (1 / (index : ℝ))
      (job.height - 1 / ((index : ℝ) + 1))) :
    bin ∈ workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)) := by
  have heligible := ActualJobAllocation.assignment_subset_window labels m job key hjob hmember
  have hN := Sources.positive_fractionalLoad_eligible N _ _ hpositive
  have hbounds := Sources.source_support_narrow index N heligible.1 _ hN
    ((Windows.admissible_iff_profile _ _).mp heligible).2
  have hib := Finset.mem_Ico.mp hbin
  have hblow : bin ≤ index := by
    have := Bins.binStart_lower m hm bin
    omega
  have hp := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (4 / 5 : ℝ)) (3 / 4 : ℝ)
  have hup : (index : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      4 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) := by linarith [hbounds.2]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
  · have hfloor := Nat.le_floor ((by exact_mod_cast hblow : (bin : ℝ) ≤ index).trans hup)
    omega
  · exact (by exact_mod_cast hib.1 : (Bins.binStart m bin : ℝ) ≤ index).trans hup
  · have hend : (index : ℝ) < Bins.binStart m (bin + 1) := by exact_mod_cast hib.2
    linarith [hbounds.1]

theorem EntryData.positive_member_source {m : ℕ} (hm : 1 ≤ m)
    {runtime : ConstructionRuntime.State} {entry : Entry} {key : PieceId}
    (hdata : EntryData m runtime entry key) (hvalid : runtime.physical.registry.AllValid)
    (N index : ℕ) (hmember : index ∈ entry.members)
    (hpositive : 0 < Jobs.fractionalLoad N (1 / (index : ℝ))
      (entry.height - 1 / ((index : ℝ) + 1))) :
    key ∈ sourceKeys runtime.physical.registry m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) ∧
      index ∈ regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) := by
  have hassigned : index ∈ ActualJobAllocation.assignment runtime.physical.labels m
      (runtime.physical.registry.records key) key := hdata.2.2.2.1 ▸ hmember
  have hactual := hassigned
  rw [ActualJobAllocation.assignment_eq_biUnion _ m hm] at hactual
  obtain ⟨bin, hcomplete, hbin⟩ := Finset.mem_biUnion.mp hactual
  have hib := (Finset.mem_filter.mp hbin).1
  have hpos : 0 < Jobs.fractionalLoad N (1 / (index : ℝ))
      ((runtime.physical.registry.records key).height - 1 / ((index : ℝ) + 1)) := by
    simpa only [hdata.2.2.1] using hpositive
  have hworking := working_bin_of_positive_member hm N _ (hvalid key hdata.2.1)
    runtime.physical.labels key hassigned hib hpos
  exact ⟨Finset.mem_filter.mpr ⟨hdata.2.1, bin, hworking, hcomplete⟩,
    Finset.mem_biUnion.mpr ⟨bin, hworking, hib⟩⟩

theorem EntryData.positive_source {m : ℕ} (hm : 1 ≤ m)
    {runtime : ConstructionRuntime.State} {entry : Entry} {key : PieceId}
    (hdata : EntryData m runtime entry key) (hvalid : runtime.physical.registry.AllValid)
    (N : ℕ) (hpositive : 0 < entry.load N) :
    key ∈ sourceKeys runtime.physical.registry m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) := by
  have hex : ∃ index ∈ entry.members,
      0 < Jobs.fractionalLoad N (1 / (index : ℝ)) (entry.height - 1 / ((index : ℝ) + 1)) := by
    by_contra hn
    push_neg at hn
    exact (not_le_of_gt hpositive) (Finset.sum_nonpos hn)
  obtain ⟨index, hindex, hpos⟩ := hex
  exact (hdata.positive_member_source hm hvalid N index hindex hpos).1

/-- Source-key freezing recovers the actual immutable height for every positive
entry; it does not assert that labels had already been revealed at the freeze. -/
theorem positive_entry_frozen_source {m : ℕ} (hm : 1 ≤ m)
    (horizon first last : ℕ) (sample : AdaptiveQueries.Sample) (horder : first ≤ last)
    (N : ℕ) (hS : (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hfreeze : (run m horizon first sample).physical.cursor = physicalFreezeIndex m N)
    (hvalid : (run m horizon last sample).physical.registry.AllValid)
    (hearly : (run m horizon last sample).physical.registry.CreationEarly)
    (entry : Entry) (key : PieceId) (hdata : EntryData m (run m horizon last sample) entry key)
    (hpositive : 0 < entry.load N) :
    key ∈ sourceKeys (run m horizon first sample).physical.registry m
      (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) ∧
      ((run m horizon first sample).physical.registry.records key).height = entry.height := by
  have hkey := hdata.positive_source hm hvalid N hpositive
  rw [run_sourceKeys_frozen hm horizon first last sample horder N hS hfreeze hvalid hearly] at hkey
  have hregistered := (Finset.mem_filter.mp hkey).1
  have hpersist := (run_registry_persists m horizon sample horder).2 key hregistered
  exact ⟨hkey, hpersist.2.1.symm.trans hdata.2.2.1⟩

theorem eventually_rowOccurred_frozen_source (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ (horizon time first last : ℕ) (sample : AdaptiveQueries.Sample) (N : ℕ) entry key,
      time ≤ last → first ≤ last →
      (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
      RowOccurred m horizon time sample entry → entry.parent = some key → 0 < entry.load N →
      key ∈ sourceKeys (run m horizon first sample).physical.registry m
        (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))) ∧
        ((run m horizon first sample).physical.registry.records key).height = entry.height := by
  obtain ⟨b, hb, hinvariant⟩ := eventually_run_invariant a ha haUpper
  refine ⟨b, hb, ?_⟩
  intro m hm horizon time first last sample N entry key htime hfirst hS hfreeze hoccurred hparent hpositive
  obtain ⟨later⟩ := hinvariant m hm horizon last sample
  have hdata := rowOccurred_inherited_data_at_future (hb.trans hm) horizon time sample
    (fun index _ => hinvariant m hm horizon index sample) entry key hoccurred hparent htime
  exact positive_entry_frozen_source (hb.trans hm) horizon first last sample hfirst N hS hfreeze
    later.certificate.core.valid_records later.frame.creation_early entry key hdata hpositive

end
end TailPacking.RuntimeInherited
