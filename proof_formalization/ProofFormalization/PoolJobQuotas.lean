import ProofFormalization.FixedPoolOverflow
import ProofFormalization.ActualJobAllocation

namespace TailPacking.FixedPoolPrincipal

open Set Scheduling
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Removing unneeded global bins preserves the exact cumulative length before every listed bin. -/
theorem prefixLength_eq_actual_prefix {jobs bins : ℕ} (P : Pool jobs bins)
    (hcover : CoversWindows P) (r : Fin jobs) (b : Fin bins) (job : JobRecord)
    (hheight : job.height = jobHeight P r) :
    prefixLength P r b = WholeQuotas.prefixLength
      (ActualJobAllocation.retainedBinLength P.initial job) (P.binIndex b) := by
  have heq : (Finset.univ.filter (fun a : Fin bins => a < b ∧ supported P r a)).map P.binIndex.toEmbedding =
      (Finset.range (P.binIndex b)).filter (fun k => k ∈ Bins.completeBins P.initial (jobHeight P r)) := by
    ext k
    constructor
    · intro hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hk
      have ha' := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (P.binIndex.strictMono ha'.1), ha'.2⟩
    · intro hk
      obtain ⟨hklt, hks⟩ := Finset.mem_filter.mp hk
      obtain ⟨a, ha⟩ := hcover r k hks
      have hab : a < b := by
        apply P.binIndex.lt_iff_lt.mp
        simpa only [ha] using Finset.mem_range.mp hklt
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab,
        by simpa only [supported, ha] using hks⟩, ha⟩
  unfold WholeQuotas.prefixLength ActualJobAllocation.retainedBinLength
  rw [hheight, ← Finset.sum_filter, ← heq, Finset.sum_map]
  rfl

/-- The two implementations of the paper's actual cumulative floor quotas coincide.
No fields about creation time, assignment or started status are silently replaced. -/
theorem actualQuota_eq_jobQuota {jobs bins : ℕ} (P : Pool jobs bins) (hcover : CoversWindows P)
    (r : Fin jobs) (b : Fin bins) (u : ℝ) (job : JobRecord)
    (hwidth : job.width = P.width r) (hheight : job.height = jobHeight P r) :
    actualQuota P r b u = ActualJobAllocation.jobQuota P.initial job u (P.binIndex b) := by
  by_cases hb : supported P r b
  · have hfirst := actualQuota_eq P r b u hb
    have hsecond := ActualJobAllocation.jobQuota_cast_eq_quotaAtLengths P.initial job u (P.binIndex b)
    have hbmem : P.binIndex b ∈ Bins.completeBins P.initial (jobHeight P r) := hb
    have hl : ActualJobAllocation.retainedBinLength P.initial job (P.binIndex b) = capacity P b := by
      simp only [ActualJobAllocation.retainedBinLength, hheight, if_pos hbmem, capacity]
    have hd : job.demand = demand P r := by simp only [JobRecord.demand, hwidth, hheight, demand]
    rw [hl, hd, hheight, ← prefixLength_eq_actual_prefix P hcover r b job hheight] at hsecond
    exact_mod_cast hfirst.trans hsecond.symm
  · rw [actualQuota_zero_off_support P r b u hb]
    symm
    exact ActualJobAllocation.jobQuota_zero_outside P.initial job u (P.binIndex b)
      (by simpa only [hheight] using hb)

/-- The ordered comparison-bin support maps onto all actual complete bins. -/
theorem support_map_eq_completeBins {jobs bins : ℕ} (P : Pool jobs bins)
    (hcover : CoversWindows P) (r : Fin jobs) :
    (support P r).map P.binIndex.toEmbedding = Bins.completeBins P.initial (jobHeight P r) := by
  ext b
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact (Finset.mem_filter.mp ha).2
  · intro hb
    obtain ⟨a, ha⟩ := hcover r b hb
    exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa only [supported, ha] using hb⟩, ha⟩

/-- Each actual pooled job has exactly its demand many distinguishable copies. -/
theorem sum_actualQuota_eq_demand {jobs bins : ℕ} (P : Pool jobs bins) (hcover : CoversWindows P)
    (r : Fin jobs) (job : JobRecord) (hwidth : job.width = P.width r)
    (hheight : job.height = jobHeight P r) (hretained : (retained P r).Nonempty)
    (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : (∑ b, actualQuota P r b u) = demand P r := by
  have hs := ActualJobAllocation.jobQuota_total P.initial P.initial_pos job u
    (by simpa only [hheight] using hretained) hu
  have hd : job.demand = demand P r := by simp only [JobRecord.demand, hwidth, hheight, demand]
  rw [hd, hheight, ← support_map_eq_completeBins P hcover r, Finset.sum_map] at hs
  have heach : ∀ b, actualQuota P r b u = ActualJobAllocation.jobQuota P.initial job u (P.binIndex b) :=
    fun b => actualQuota_eq_jobQuota P hcover r b u job hwidth hheight
  rw [← hs]
  change (∑ b, actualQuota P r b u) = ∑ b ∈ support P r,
    ActualJobAllocation.jobQuota P.initial job u (P.binIndex b)
  simp_rw [← heach]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  exact actualQuota_zero_off_support P r b u (by simpa [support] using hb)

end
end TailPacking.FixedPoolPrincipal
