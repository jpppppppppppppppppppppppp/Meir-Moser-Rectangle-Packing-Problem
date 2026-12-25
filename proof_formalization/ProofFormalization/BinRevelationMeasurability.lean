import ProofFormalization.BinRevelation
import ProofFormalization.PhysicalMeasurability

/-! Measurability of actual finite source-pool enumeration and bin revelation. -/

namespace TailPacking.BinRevelationMeasurability

open Set MeasureTheory PackingState Scheduling ProtocolMeasurability
  PhysicalMeasurability AllocationMeasurability

noncomputable section

set_option maxHeartbeats 1000000

attribute [local irreducible] Bins.binStart Bins.binLength

local instance permutation_measurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

instance optionalBinLabels_measurableSpace (size : ℕ) :
    MeasurableSpace (Option (Fin size → IndexLabel)) := ⊤

theorem measurable_pool {Input : Type*} [MeasurableSpace Input]
    (registry : Input → Registry) (origin bin : Input → ℕ)
    (hr : Measurable registry) (hm : Measurable origin) (hb : Measurable bin) :
    Measurable (fun input => BinRevelation.pool (registry input) (origin input) (bin input)) := by
  classical
  apply measurable_dynamic_finset_filter
  · exact measurable_registry_registered.comp hr
  · intro key
    have hheight := measurable_job_height.comp
      ((measurable_pi_apply key).comp (measurable_registry_records.comp hr))
    have hbins := measurable_completeBins_joint.comp (hm.prodMk hheight)
    exact (hb.prodMk hbins) ((Set.to_countable
      {pair : ℕ × Finset ℕ | pair.1 ∈ pair.2}).measurableSet)

theorem measurable_quota {Input : Type*} [MeasurableSpace Input]
    (registry : Input → Registry) (origin bin : Input → ℕ) (marks : Input → PieceId → ℝ)
    (hr : Measurable registry) (hm : Measurable origin) (hb : Measurable bin) (hu : Measurable marks) :
    Measurable (fun input => BinRevelation.quota (registry input) (origin input) (bin input) (marks input)) := by
  apply measurable_pi_lambda
  intro key
  have hrecord : Measurable (fun input => (registry input).records key) :=
    (measurable_pi_apply key).comp (measurable_registry_records.comp hr)
  have hmark : Measurable (fun input => marks input key) := (measurable_pi_apply key).comp hu
  change Measurable ((fun raw : (ℕ × ℕ) × JobRecord × ℝ =>
    ActualJobAllocation.jobQuota raw.1.1 raw.2.1 raw.2.2 raw.1.2) ∘
      (fun input => ((origin input, bin input), (registry input).records key, marks input key)))
  exact measurable_jobQuota_joint.comp ((hm.prodMk hb).prodMk (hrecord.prodMk hmark))

theorem measurable_dynamic_nat_sum {Input Key : Type*} [MeasurableSpace Input]
    [Countable Key] [DecidableEq Key] [MeasurableSpace (Finset Key)]
    [MeasurableSingletonClass (Finset Key)]
    (indices : Input → Finset Key) (values : Input → Key → ℕ)
    (hi : Measurable indices) (hv : Measurable values) :
    Measurable (fun input => ∑ key ∈ indices input, values input key) := by
  have h : Measurable (fun pair : Finset Key × (Key → ℕ) => ∑ key ∈ pair.1, pair.2 key) := by
    apply measurable_from_prod_countable_right
    intro fixed
    exact Finset.measurable_sum fixed (fun key _ => measurable_pi_apply key)
  exact h.comp (hi.prodMk hv)

theorem measurable_occupancy {Input : Type*} [MeasurableSpace Input]
    (registry : Input → Registry) (origin bin : Input → ℕ) (marks : Input → PieceId → ℝ)
    (hr : Measurable registry) (hm : Measurable origin) (hb : Measurable bin) (hu : Measurable marks) :
    Measurable (fun input => BinRevelation.occupancy (registry input) (origin input) (bin input) (marks input)) :=
  measurable_dynamic_nat_sum _ _ (measurable_pool registry origin bin hr hm hb)
    (measurable_quota registry origin bin marks hr hm hb hu)

theorem measurableSet_good {Input : Type*} [MeasurableSpace Input]
    (registry : Input → Registry) (origin bin : Input → ℕ) (marks : Input → PieceId → ℝ)
    (hr : Measurable registry) (hm : Measurable origin) (hb : Measurable bin) (hu : Measurable marks) :
    MeasurableSet {input | BinRevelation.Good (registry input) (origin input) (bin input) (marks input)} := by
  have hocc : Measurable (fun input => BinRevelation.occupancy
      (registry input) (origin input) (bin input) (marks input)) :=
    measurable_occupancy registry origin bin marks hr hm hb hu
  have hlength : Measurable (fun input => Bins.binLength (Bins.binStart (origin input) (bin input))) :=
    (Measurable.of_discrete : Measurable (fun pair : ℕ × ℕ =>
      Bins.binLength (Bins.binStart pair.1 pair.2))).comp (hm.prodMk hb)
  have h := (hocc.prodMk hlength) ((Set.to_countable
    {pair : ℕ × ℕ | (pair.1 : ℝ) ≤ (9 / 10 : ℝ) * (pair.2 : ℝ)}).measurableSet)
  change MeasurableSet {input | (BinRevelation.occupancy (registry input) (origin input)
    (bin input) (marks input) : ℝ) ≤ (9 / 10 : ℝ) * (Bins.binLength (Bins.binStart (origin input) (bin input)) : ℝ)} at h
  exact h

/-- This auxiliary total map uses exactly the original owner for valid
capacity; invalid data has an explicit all-main fallback. -/
def totalLabels (size : ℕ) (pool : Finset PieceId) (quota : PieceId → ℕ)
    (permutation : Equiv.Perm (Fin size)) : Fin size → IndexLabel := by
  classical
  exact if h : (∑ key : pool, quota key) ≤ size then fun position =>
    LabelLedger.inheritedLabel ((BinLabels.owner (fun key : pool => quota key) size h permutation position).map Subtype.val)
    else fun _ => .main

theorem measurable_totalLabels (size : ℕ) : Measurable
    (fun input : Finset PieceId × (PieceId → ℕ) × Equiv.Perm (Fin size) =>
      totalLabels size input.1 input.2.1 input.2.2) := by
  have hfixed : ∀ pool : Finset PieceId, Measurable
      (fun input : (PieceId → ℕ) × Equiv.Perm (Fin size) => totalLabels size pool input.1 input.2) := by
    intro pool
    have hquotas : Measurable (fun input : (PieceId → ℕ) × Equiv.Perm (Fin size) =>
        fun key : pool => input.1 key) := by
      apply measurable_pi_lambda
      intro key
      exact (measurable_pi_apply key.val).comp measurable_fst
    classical
    let evaluate : (pool → ℕ) × Equiv.Perm (Fin size) → Fin size → IndexLabel := fun input =>
      if h : (∑ key : pool, input.1 key) ≤ size then fun position =>
        LabelLedger.inheritedLabel ((BinLabels.owner input.1 size h input.2 position).map Subtype.val)
      else fun _ => .main
    exact (Measurable.of_discrete : Measurable evaluate).comp (hquotas.prodMk measurable_snd)
  exact measurable_from_prod_countable_right hfixed

theorem labels_eq_totalLabels (registry : Registry) (origin bin : ℕ) (marks : PieceId → ℝ)
    (hgood : BinRevelation.Good registry origin bin marks)
    (permutation : Equiv.Perm (Fin (Bins.binLength (Bins.binStart origin bin)))) :
    BinRevelation.labels registry origin bin marks hgood permutation =
      totalLabels (Bins.binLength (Bins.binStart origin bin)) (BinRevelation.pool registry origin bin)
        (BinRevelation.quota registry origin bin marks) permutation := by
  rw [totalLabels, dif_pos (BinRevelation.capacity_of_good hgood)]
  rfl

theorem measurable_evaluate (origin bin : ℕ) : Measurable
    (fun input : Registry × (PieceId → ℝ) × ℝ => BinRevelation.evaluate input.1 origin bin input.2.1 input.2.2) := by
  classical
  have hgood := measurableSet_good (Input := Registry × (PieceId → ℝ) × ℝ)
    Prod.fst (fun _ => origin) (fun _ => bin) (fun input => input.2.1)
    measurable_fst measurable_const measurable_const measurable_snd.fst
  have hpool := measurable_pool (Input := Registry × (PieceId → ℝ) × ℝ)
    Prod.fst (fun _ => origin) (fun _ => bin) measurable_fst measurable_const measurable_const
  have hquotas := measurable_quota (Input := Registry × (PieceId → ℝ) × ℝ)
    Prod.fst (fun _ => origin) (fun _ => bin) (fun input => input.2.1)
    measurable_fst measurable_const measurable_const measurable_snd.fst
  have hlabels := (measurable_totalLabels (Bins.binLength (Bins.binStart origin bin))).comp
    (hpool.prodMk (hquotas.prodMk ((FiniteSampling.measurable_samplePermutation _).comp measurable_snd.snd)))
  have h := Measurable.ite (g := fun _ => none) hgood
    ((Measurable.of_discrete : Measurable (some : (Fin (Bins.binLength (Bins.binStart origin bin)) → IndexLabel) → _)).comp hlabels)
    measurable_const
  convert h using 1
  funext input
  unfold BinRevelation.evaluate
  split_ifs with hg
  · rw [labels_eq_totalLabels]
    rfl
  · rfl

end

end TailPacking.BinRevelationMeasurability
