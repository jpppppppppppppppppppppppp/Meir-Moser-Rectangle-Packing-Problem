import ProofFormalization.WholeQuotas
import ProofFormalization.RegistryGeometry
import ProofFormalization.LabelLedger

/-! Exact assignments from the actual retained-window quotas and revealed
position labels. Quota totals are derived, not assumed. -/

namespace TailPacking.ActualJobAllocation

open Set PackingState Scheduling

noncomputable section

def binCount (job : JobRecord) : ℕ := Bins.windowRight job.height + 1

def retainedBinLength (m : ℕ) (job : JobRecord) (bin : ℕ) : ℕ :=
  if bin ∈ Bins.completeBins m job.height then Bins.binLength (Bins.binStart m bin) else 0

def jobQuota (m : ℕ) (job : JobRecord) (mark : ℝ) (bin : ℕ) : ℕ :=
  WholeQuotas.quota job.demand (Bins.retainedWindow m job.height).card
    (retainedBinLength m job) mark bin

theorem completeBins_subset_range (m : ℕ) (job : JobRecord) :
    Bins.completeBins m job.height ⊆ Finset.range (binCount job) :=
  Finset.filter_subset _ _

theorem retainedBinLength_zero (m : ℕ) (job : JobRecord) (bin : ℕ)
    (hbin : bin ∉ Bins.completeBins m job.height) : retainedBinLength m job bin = 0 :=
  if_neg hbin

theorem prefixLength_eq_retained_card (m : ℕ) (hm : 1 ≤ m) (job : JobRecord) :
    WholeQuotas.prefixLength (retainedBinLength m job) (binCount job) =
      (Bins.retainedWindow m job.height).card := by
  have hsum : (∑ bin ∈ Bins.completeBins m job.height, retainedBinLength m job bin) =
      ∑ bin ∈ Finset.range (binCount job), retainedBinLength m job bin :=
    Finset.sum_subset (completeBins_subset_range m job)
      (fun bin _ hbin => retainedBinLength_zero m job bin hbin)
  calc
    _ = ∑ bin ∈ Bins.completeBins m job.height, retainedBinLength m job bin := hsum.symm
    _ = ∑ bin ∈ Bins.completeBins m job.height, Bins.binLength (Bins.binStart m bin) := by
      apply Finset.sum_congr rfl
      intro bin hbin
      exact if_pos hbin
    _ = _ := Bins.completeBins_length_sum m hm job.height

theorem jobQuota_zero_outside (m : ℕ) (job : JobRecord) (mark : ℝ) (bin : ℕ)
    (hbin : bin ∉ Bins.completeBins m job.height) : jobQuota m job mark bin = 0 :=
  WholeQuotas.quota_zero_length _ _ _ _ _ (retainedBinLength_zero m job bin hbin)

theorem jobQuota_total (m : ℕ) (hm : 1 ≤ m) (job : JobRecord) (mark : ℝ)
    (hretained : (Bins.retainedWindow m job.height).Nonempty)
    (hmark : mark ∈ Ico (0 : ℝ) 1) :
    (∑ bin ∈ Bins.completeBins m job.height, jobQuota m job mark bin) = job.demand := by
  have htotal : 0 < WholeQuotas.prefixLength (retainedBinLength m job) (binCount job) := by
    rw [prefixLength_eq_retained_card m hm job]
    exact Finset.card_pos.mpr hretained
  have hsum := WholeQuotas.sum_quotas_exact job.demand (binCount job)
    (retainedBinLength m job) mark htotal hmark
  rw [prefixLength_eq_retained_card m hm job] at hsum
  calc
    _ = ∑ bin ∈ Finset.range (binCount job), jobQuota m job mark bin :=
      Finset.sum_subset (completeBins_subset_range m job)
        (fun bin _ hbin => jobQuota_zero_outside m job mark bin hbin)
    _ = _ := hsum

theorem jobQuota_zero_if_empty (m : ℕ) (job : JobRecord) (mark : ℝ) (bin : ℕ)
    (hempty : Bins.retainedWindow m job.height = ∅) : jobQuota m job mark bin = 0 := by
  simp [jobQuota, hempty, WholeQuotas.quota, Quotas.prefixQuota, Quotas.scaledPrefix]

def binAssignedIndices (label : ℕ → IndexLabel) (m bin : ℕ) (key : PieceId) : Finset ℕ :=
  (LabelLedger.indices m bin).filter (fun index => label index = .inherited key)

def assignment (label : ℕ → IndexLabel) (m : ℕ) (job : JobRecord) (key : PieceId) : Finset ℕ :=
  (Bins.retainedWindow m job.height).filter (fun index => label index = .inherited key)

theorem assignment_eq_biUnion (label : ℕ → IndexLabel) (m : ℕ) (hm : 1 ≤ m)
    (job : JobRecord) (key : PieceId) :
    assignment label m job key = (Bins.completeBins m job.height).biUnion
      (fun bin => binAssignedIndices label m bin key) := by
  classical
  ext index
  simp only [assignment, binAssignedIndices, Finset.mem_filter, Finset.mem_biUnion]
  rw [← Bins.completeBins_biUnion_eq_retainedWindow m hm job.height]
  simp only [Finset.mem_biUnion, LabelLedger.indices]
  tauto

theorem binAssignedIndices_disjoint (label : ℕ → IndexLabel) (m : ℕ) (hm : 1 ≤ m)
    (key : PieceId) {left right : ℕ} (hne : left ≠ right) :
    Disjoint (binAssignedIndices label m left key) (binAssignedIndices label m right key) :=
  (LabelLedger.indices_disjoint m hm hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem assignment_card_of_bin_counts (label : ℕ → IndexLabel) (m : ℕ) (hm : 1 ≤ m)
    (job : JobRecord) (key : PieceId) (mark : ℝ)
    (hretained : (Bins.retainedWindow m job.height).Nonempty) (hmark : mark ∈ Ico (0 : ℝ) 1)
    (hbin : ∀ bin ∈ Bins.completeBins m job.height,
      (binAssignedIndices label m bin key).card = jobQuota m job mark bin) :
    (assignment label m job key).card = job.demand := by
  rw [assignment_eq_biUnion label m hm job key]
  rw [Finset.card_biUnion (fun left _ right _ hne => binAssignedIndices_disjoint label m hm key hne)]
  calc
    _ = ∑ bin ∈ Bins.completeBins m job.height, jobQuota m job mark bin :=
      Finset.sum_congr rfl hbin
    _ = _ := jobQuota_total m hm job mark hretained hmark

theorem assignment_subset_window (label : ℕ → IndexLabel) (m : ℕ) (job : JobRecord)
    (key : PieceId) (hjob : job.Valid) :
    (↑(assignment label m job key) : Set ℕ) ⊆ Windows.admissible job.height := by
  intro index hindex
  have hretained : index ∈ Bins.retainedWindow m job.height := (Finset.mem_filter.mp hindex).1
  have hinterval := Bins.retainedIndices_subset (Bins.binStart m) _ _ hretained
  rw [Bins.admissible_eq_Ico job.height hjob.2.2.2.1 (Windows.admissible_finite hjob.1)]
  exact hinterval

theorem binAssignedIndices_eq_map (label : ℕ → IndexLabel) (m bin : ℕ) (key : PieceId)
    (labels : Fin (Bins.binLength (Bins.binStart m bin)) → IndexLabel)
    (hlabels : ∀ position, label (LabelLedger.slotNumbering m bin position) = labels position) :
    binAssignedIndices label m bin key =
      (Finset.univ.filter (fun position => labels position = .inherited key)).map
        (LabelLedger.slotNumbering m bin) := by
  classical
  ext index
  constructor
  · intro hindex
    obtain ⟨hindex, hlabel⟩ := Finset.mem_filter.mp hindex
    have hinterval := Finset.mem_Ico.mp hindex
    rw [Bins.binStart] at hinterval
    let position : Fin (Bins.binLength (Bins.binStart m bin)) :=
      ⟨index - Bins.binStart m bin, by omega⟩
    have heq : LabelLedger.slotNumbering m bin position = index := by
      dsimp [LabelLedger.slotNumbering, position]
      omega
    refine Finset.mem_map.mpr ⟨position, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
    rw [← heq, hlabels] at hlabel
    exact hlabel
  · intro hindex
    obtain ⟨position, hposition, rfl⟩ := Finset.mem_map.mp hindex
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hlt := position.isLt
      change Bins.binStart m bin + position ∈ Finset.Ico _ _
      rw [Finset.mem_Ico, Bins.binStart]
      omega
    · exact (hlabels position).trans (Finset.mem_filter.mp hposition).2

theorem inheritedLabel_eq_job_iff {Job : Type*} (keys : Job → PieceId)
    (hinjective : Function.Injective keys) (owner : Option Job) (job : Job) :
    LabelLedger.inheritedLabel (owner.map keys) = .inherited (keys job) ↔ owner = some job := by
  cases owner with
  | none => simp [LabelLedger.inheritedLabel]
  | some other =>
      simp only [Option.map_some, LabelLedger.inheritedLabel, IndexLabel.inherited.injEq, Option.some.injEq]
      exact hinjective.eq_iff

/-- Count actual inherited labels by the position-to-label permutation, using
the inverse-permutation copy correspondence already proved in `BinLabels`. -/
theorem actual_bin_assigned_card {Job : Type*} [Fintype Job]
    (label : ℕ → IndexLabel) (m bin : ℕ) (quota : Job → ℕ)
    (hcapacity : (∑ job, quota job) ≤ Bins.binLength (Bins.binStart m bin))
    (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart m bin))))
    (keys : Job → PieceId) (hinjective : Function.Injective keys) (job : Job)
    (hlabels : ∀ position, label (LabelLedger.slotNumbering m bin position) =
      LabelLedger.inheritedLabel ((BinLabels.owner quota _ hcapacity permutation position).map keys)) :
    (binAssignedIndices label m bin (keys job)).card = quota job := by
  rw [binAssignedIndices_eq_map label m bin (keys job) _ hlabels, Finset.card_map]
  have heq : Finset.univ.filter (fun position =>
      LabelLedger.inheritedLabel ((BinLabels.owner quota _ hcapacity permutation position).map keys) =
        .inherited (keys job)) = BinLabels.assignedPositions quota _ hcapacity permutation job := by
    ext position
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BinLabels.assignedPositions,
      inheritedLabel_eq_job_iff keys hinjective]
  rw [heq]
  exact BinLabels.assignedPositions_card quota _ hcapacity permutation job

/-- The final assignment is the literal retained-window filter of the actual
labels. Both its size and its admissibility are derived from the original quotas. -/
theorem actual_assignment_exact {Job : Type*} [Fintype Job]
    (label : ℕ → IndexLabel) (m : ℕ) (hm : 1 ≤ m) (records : Job → JobRecord)
    (keys : Job → PieceId) (hinjective : Function.Injective keys) (marks : Job → ℝ)
    (hcapacity : ∀ bin, (∑ job, jobQuota m (records job) (marks job) bin) ≤
      Bins.binLength (Bins.binStart m bin))
    (permutation : ∀ bin, Equiv.Perm (Fin (Bins.binLength (Bins.binStart m bin))))
    (hlabels : ∀ bin position, label (LabelLedger.slotNumbering m bin position) =
      LabelLedger.inheritedLabel ((BinLabels.owner
        (fun job => jobQuota m (records job) (marks job) bin) _ (hcapacity bin)
          (permutation bin) position).map keys))
    (job : Job) (hjob : (records job).Valid)
    (hretained : (Bins.retainedWindow m (records job).height).Nonempty)
    (hmark : marks job ∈ Ico (0 : ℝ) 1) :
    (assignment label m (records job) (keys job)).card = (records job).demand ∧
      (↑(assignment label m (records job) (keys job)) : Set ℕ) ⊆ Windows.admissible (records job).height := by
  refine ⟨assignment_card_of_bin_counts label m hm (records job) (keys job) (marks job)
    hretained hmark ?_, assignment_subset_window label m (records job) (keys job) hjob⟩
  intro bin _
  exact actual_bin_assigned_card label m bin _ (hcapacity bin) (permutation bin) keys hinjective job
    (hlabels bin)

theorem actual_assignment_valid_and_loads {Job : Type*} [Fintype Job]
    (label : ℕ → IndexLabel) (m : ℕ) (hm : 1 ≤ m) (records : Job → JobRecord)
    (keys : Job → PieceId) (hinjective : Function.Injective keys) (marks : Job → ℝ)
    (hcapacity : ∀ bin, (∑ job, jobQuota m (records job) (marks job) bin) ≤
      Bins.binLength (Bins.binStart m bin))
    (permutation : ∀ bin, Equiv.Perm (Fin (Bins.binLength (Bins.binStart m bin))))
    (hlabels : ∀ bin position, label (LabelLedger.slotNumbering m bin position) =
      LabelLedger.inheritedLabel ((BinLabels.owner
        (fun job => jobQuota m (records job) (marks job) bin) _ (hcapacity bin)
          (permutation bin) position).map keys))
    (job : Job) (hjob : (records job).Valid)
    (hretained : (Bins.retainedWindow m (records job).height).Nonempty)
    (hmark : marks job ∈ Ico (0 : ℝ) 1) :
    ((records job).assign (assignment label m (records job) (keys job))).Valid ∧
      ∀ N, Jobs.fractionalLoad N
        ((records job).assign (assignment label m (records job) (keys job))).width
        ((records job).assign (assignment label m (records job) (keys job))).height =
          Jobs.fractionalLoad N (records job).width (records job).height := by
  obtain ⟨hcard, hwindow⟩ := actual_assignment_exact label m hm records keys hinjective marks
    hcapacity permutation hlabels job hjob hretained hmark
  exact ⟨JobRecord.assign_valid hjob _ hcard hwindow, fun N => JobRecord.assign_preserves_load _ _ N⟩

theorem assignments_disjoint (label : ℕ → IndexLabel) (m : ℕ) (left right : JobRecord)
    (leftKey rightKey : PieceId) (hne : leftKey ≠ rightKey) :
    Disjoint (assignment label m left leftKey) (assignment label m right rightKey) := by
  apply Finset.disjoint_left.mpr
  intro index hleft hright
  have h₁ := (Finset.mem_filter.mp hleft).2
  have h₂ := (Finset.mem_filter.mp hright).2
  exact hne (IndexLabel.inherited.inj (h₁.symm.trans h₂))

/-- Only the bins belonging to this job's retained window need certificates.
No capacity or label hypothesis is imposed on any other bin. -/
theorem actual_assignment_exact_on_completeBins {Job : Type*} [Fintype Job]
    (label : ℕ → IndexLabel) (m : ℕ) (hm : 1 ≤ m) (records : Job → JobRecord)
    (keys : Job → PieceId) (hinjective : Function.Injective keys) (marks : Job → ℝ) (job : Job)
    (hcapacity : ∀ bin ∈ Bins.completeBins m (records job).height,
      (∑ other, jobQuota m (records other) (marks other) bin) ≤ Bins.binLength (Bins.binStart m bin))
    (permutation : ∀ bin, bin ∈ Bins.completeBins m (records job).height →
      Equiv.Perm (Fin (Bins.binLength (Bins.binStart m bin))))
    (hlabels : ∀ bin hbin position, label (LabelLedger.slotNumbering m bin position) =
      LabelLedger.inheritedLabel ((BinLabels.owner
        (fun other => jobQuota m (records other) (marks other) bin) _ (hcapacity bin hbin)
          (permutation bin hbin) position).map keys))
    (hjob : (records job).Valid) (hretained : (Bins.retainedWindow m (records job).height).Nonempty)
    (hmark : marks job ∈ Ico (0 : ℝ) 1) :
    (assignment label m (records job) (keys job)).card = (records job).demand ∧
      (↑(assignment label m (records job) (keys job)) : Set ℕ) ⊆ Windows.admissible (records job).height := by
  refine ⟨assignment_card_of_bin_counts label m hm (records job) (keys job) (marks job)
    hretained hmark ?_, assignment_subset_window label m (records job) (keys job) hjob⟩
  intro bin hbin
  exact actual_bin_assigned_card label m bin _ (hcapacity bin hbin) (permutation bin hbin)
    keys hinjective job (hlabels bin hbin)

theorem actual_assignment_valid_on_completeBins {Job : Type*} [Fintype Job]
    (label : ℕ → IndexLabel) (m : ℕ) (hm : 1 ≤ m) (records : Job → JobRecord)
    (keys : Job → PieceId) (hinjective : Function.Injective keys) (marks : Job → ℝ) (job : Job)
    (hcapacity : ∀ bin ∈ Bins.completeBins m (records job).height,
      (∑ other, jobQuota m (records other) (marks other) bin) ≤ Bins.binLength (Bins.binStart m bin))
    (permutation : ∀ bin, bin ∈ Bins.completeBins m (records job).height →
      Equiv.Perm (Fin (Bins.binLength (Bins.binStart m bin))))
    (hlabels : ∀ bin hbin position, label (LabelLedger.slotNumbering m bin position) =
      LabelLedger.inheritedLabel ((BinLabels.owner
        (fun other => jobQuota m (records other) (marks other) bin) _ (hcapacity bin hbin)
          (permutation bin hbin) position).map keys))
    (hjob : (records job).Valid) (hretained : (Bins.retainedWindow m (records job).height).Nonempty)
    (hmark : marks job ∈ Ico (0 : ℝ) 1) :
    ((records job).assign (assignment label m (records job) (keys job))).Valid := by
  obtain ⟨hcard, hwindow⟩ := actual_assignment_exact_on_completeBins label m hm records keys hinjective
    marks job hcapacity permutation hlabels hjob hretained hmark
  exact JobRecord.assign_valid hjob _ hcard hwindow

/-- The positivity of the quota denominator follows uniformly from the paper's
large-scale bin-deletion estimate, rather than from job validity alone. -/
theorem eventually_job_retained_nonempty :
    ∃ threshold : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ job : JobRecord,
      threshold ≤ 1 / job.height → (m : ℝ) ≤ 1 / job.height →
        (Bins.retainedWindow m job.height).Nonempty := by
  obtain ⟨threshold, hthreshold⟩ := Bins.eventually_retainedWindow_nonempty
  refine ⟨threshold, ?_⟩
  intro m hm job hscale hstart
  simpa only [one_div_one_div] using hthreshold (1 / job.height) hscale m hm hstart

theorem eventually_jobQuota_total :
    ∃ threshold : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ job : JobRecord,
      threshold ≤ 1 / job.height → (m : ℝ) ≤ 1 / job.height → ∀ mark : ℝ,
      mark ∈ Ico (0 : ℝ) 1 →
        (∑ bin ∈ Bins.completeBins m job.height, jobQuota m job mark bin) = job.demand := by
  obtain ⟨threshold, hthreshold⟩ := eventually_job_retained_nonempty
  refine ⟨threshold, ?_⟩
  intro m hm job hscale hstart mark hmark
  exact jobQuota_total m hm job mark (hthreshold m hm job hscale hstart) hmark

theorem jobQuota_cast_eq_quotaAtLengths (m : ℕ) (job : JobRecord) (mark : ℝ) (bin : ℕ) :
    (jobQuota m job mark bin : ℤ) =
      Bins.quotaAtLengths job.demand (retainedBinLength m job bin)
        (Bins.retainedWindow m job.height).card
        (WholeQuotas.prefixLength (retainedBinLength m job) bin) mark := by
  unfold jobQuota
  rw [WholeQuotas.quota_cast]
  unfold Quotas.prefixQuota Quotas.scaledPrefix Bins.quotaAtLengths
  dsimp only
  rw [WholeQuotas.prefixLength_succ]

/-- Enumerate the actual assigned integer indices in increasing order for row
materialization; no fresh indices are introduced by this enumeration. -/
def sortedAssignment (label : ℕ → IndexLabel) (m : ℕ) (job : JobRecord) (key : PieceId)
    (hcard : (assignment label m job key).card = job.demand) : Fin job.demand ↪o ℕ :=
  (assignment label m job key).orderEmbOfFin hcard

theorem sortedAssignment_range (label : ℕ → IndexLabel) (m : ℕ) (job : JobRecord) (key : PieceId)
    (hcard : (assignment label m job key).card = job.demand) :
    Set.range (sortedAssignment label m job key hcard) = (assignment label m job key : Set ℕ) :=
  Finset.range_orderEmbOfFin _ _

theorem sortedAssignment_mem (label : ℕ → IndexLabel) (m : ℕ) (job : JobRecord) (key : PieceId)
    (hcard : (assignment label m job key).card = job.demand) (position : Fin job.demand) :
    sortedAssignment label m job key hcard position ∈ assignment label m job key :=
  Finset.orderEmbOfFin_mem _ _ _

theorem sortedAssignment_label (label : ℕ → IndexLabel) (m : ℕ) (job : JobRecord) (key : PieceId)
    (hcard : (assignment label m job key).card = job.demand) (position : Fin job.demand) :
    label (sortedAssignment label m job key hcard position) = .inherited key :=
  (Finset.mem_filter.mp (sortedAssignment_mem label m job key hcard position)).2

theorem sortedAssignment_window (label : ℕ → IndexLabel) (m : ℕ) (job : JobRecord) (key : PieceId)
    (hcard : (assignment label m job key).card = job.demand) (hjob : job.Valid)
    (position : Fin job.demand) :
    sortedAssignment label m job key hcard position ∈ Windows.admissible job.height :=
  assignment_subset_window label m job key hjob (sortedAssignment_mem label m job key hcard position)

theorem jobQuota_zero_demand (m : ℕ) (job : JobRecord) (mark : ℝ) (bin : ℕ)
    (hdemand : job.demand = 0) : jobQuota m job mark bin = 0 := by
  simp [jobQuota, hdemand, WholeQuotas.quota, Quotas.prefixQuota, Quotas.scaledPrefix]

theorem jobQuota_total_of_retained_or_zero (m : ℕ) (hm : 1 ≤ m) (job : JobRecord) (mark : ℝ)
    (hretained : (Bins.retainedWindow m job.height).Nonempty ∨ job.demand = 0)
    (hmark : mark ∈ Ico (0 : ℝ) 1) :
    (∑ bin ∈ Bins.completeBins m job.height, jobQuota m job mark bin) = job.demand := by
  rcases hretained with hnonempty | hzero
  · exact jobQuota_total m hm job mark hnonempty hmark
  · simp only [jobQuota_zero_demand m job mark _ hzero, Finset.sum_const_zero, hzero]

end
end TailPacking.ActualJobAllocation
