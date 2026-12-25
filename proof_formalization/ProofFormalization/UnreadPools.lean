import ProofFormalization.AdaptiveQueries

/-! Joint deferred-decision law for an entire fixed unread pool.
The factorization is localized to histories which have not queried the pool;
no global no-query assumption and no conditioning on success are imposed. -/

namespace TailPacking.AdaptiveQueries

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Agreement on the coordinates actually queried in the first execution forces
identical transcripts, even when the second execution is chosen adversarially. -/
theorem history_eq_of_agree_on_read (policy : Policy) (time : ℕ) (sample other : Sample)
    (hagree : ∀ index : Fin time, other (history policy time sample index).1 =
      sample (history policy time sample index).1) :
    history policy time other = history policy time sample := by
  induction time with
  | zero => rfl
  | succ time ih =>
      have hprevious : ∀ index : Fin time,
          other (history policy time sample index).1 = sample (history policy time sample index).1 := by
        intro index
        simpa only [history_castSucc] using hagree index.castSucc
      have hlast : other (nextKey policy time sample) = sample (nextKey policy time sample) := by
        simpa only [history_last] using hagree (Fin.last time)
      have heq := ih hprevious
      simp only [history]
      rw [heq]
      congr 1
      exact Prod.ext rfl hlast

def poolInformation (pool : Set ℕ) : MeasurableSpace Sample :=
  ⨆ (key : ℕ) (_ : key ∈ pool), MeasurableSpace.comap (fun sample : Sample => sample key)
    (inferInstance : MeasurableSpace ℝ)

theorem poolInformation_le (pool : Set ℕ) :
    poolInformation pool ≤ (inferInstance : MeasurableSpace Sample) :=
  iSup_le fun key => iSup_le fun _ => (measurable_pi_apply key).comap_le

def erasePool (pool : Set ℕ) (sample : Sample) : Sample :=
  fun key => @ite ℝ (key ∈ pool) (Classical.propDecidable _) 0 (sample key)

theorem measurable_erasePool (pool : Set ℕ) :
    Measurable[poolInformation poolᶜ] (erasePool pool) := by
  apply (@measurable_pi_iff Sample ℕ (fun _ => ℝ) (poolInformation poolᶜ)
    (fun _ => inferInstance) _).mpr
  intro key
  by_cases hkey : key ∈ pool
  · simpa only [erasePool, if_pos hkey] using (measurable_const :
      Measurable[poolInformation poolᶜ] (fun _ : Sample => (0 : ℝ)))
  · have hcoord : Measurable[poolInformation poolᶜ] (fun sample : Sample => sample key) :=
      (comap_measurable (fun sample : Sample => sample key)).mono
        (le_iSup_of_le key (le_iSup_of_le hkey le_rfl)) le_rfl
    simpa only [erasePool, if_neg hkey] using hcoord

def poolUnread {time : ℕ} (pool : Set ℕ) (transcript : History time) : Prop :=
  ∀ index, (transcript index).1 ∉ pool

theorem history_erasePool_of_unread (policy : Policy) (time : ℕ) (pool : Set ℕ)
    (sample : Sample) (hunread : poolUnread pool (history policy time sample)) :
    history policy time (erasePool pool sample) = history policy time sample := by
  apply history_eq_of_agree_on_read
  intro index
  simp only [erasePool, if_neg (hunread index)]

theorem history_restorePool_of_unread (policy : Policy) (time : ℕ) (pool : Set ℕ)
    (sample : Sample) (hunread : poolUnread pool (history policy time (erasePool pool sample))) :
    history policy time sample = history policy time (erasePool pool sample) := by
  apply history_eq_of_agree_on_read
  intro index
  simp only [erasePool, if_neg (hunread index)]

def unreadHistoryEvent (policy : Policy) (time : ℕ) (pool : Set ℕ)
    (event : Set (History time)) : Set Sample :=
  {sample | history policy time sample ∈ event ∧ poolUnread pool (history policy time sample)}

theorem measurableSet_poolUnread (pool : Set ℕ) (time : ℕ) :
    MeasurableSet {transcript : History time | poolUnread pool transcript} := by
  unfold poolUnread
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro index
  exact (((measurable_pi_apply index).fst) (Set.to_countable pool).measurableSet).compl

theorem measurableSet_unreadHistoryEvent (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (pool : Set ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event) :
    MeasurableSet (unreadHistoryEvent policy time pool event) :=
  ((measurable_history policy hmeas time) hevent).inter
    ((measurable_history policy hmeas time) (measurableSet_poolUnread pool time))

theorem unreadHistoryEvent_erase_iff (policy : Policy) (time : ℕ) (pool : Set ℕ)
    (event : Set (History time)) (sample : Sample) :
    erasePool pool sample ∈ unreadHistoryEvent policy time pool event ↔
      sample ∈ unreadHistoryEvent policy time pool event := by
  constructor
  · intro h
    have heq := history_restorePool_of_unread policy time pool sample h.2
    change history policy time sample ∈ event ∧ poolUnread pool (history policy time sample)
    rw [heq]
    exact h
  · intro h
    have heq := history_erasePool_of_unread policy time pool sample h.2
    change history policy time (erasePool pool sample) ∈ event ∧
      poolUnread pool (history policy time (erasePool pool sample))
    rw [heq]
    exact h

theorem unreadHistoryEvent_measurable_complement (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (pool : Set ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event) :
    MeasurableSet[poolInformation poolᶜ] (unreadHistoryEvent policy time pool event) := by
  have heq : unreadHistoryEvent policy time pool event =
      erasePool pool ⁻¹' unreadHistoryEvent policy time pool event := by
    ext sample
    exact (unreadHistoryEvent_erase_iff policy time pool event sample).symm
  rw [heq]
  exact (measurable_erasePool pool)
    (measurableSet_unreadHistoryEvent policy hmeas time pool event hevent)

def poolMarks (pool : Set ℕ) (sample : Sample) : pool → ℝ := fun key => sample key

def poolLaw (pool : Set ℕ) : Measure (pool → ℝ) :=
  Measure.infinitePi (fun _ : pool => uniformLaw)

instance poolLaw_probability (pool : Set ℕ) : IsProbabilityMeasure (poolLaw pool) := by
  unfold poolLaw
  infer_instance

theorem measurable_poolMarks (pool : Set ℕ) : Measurable (poolMarks pool) :=
  measurable_pi_iff.mpr (fun key => measurable_pi_apply key.val)

theorem poolMarks_measurable_poolInformation (pool : Set ℕ) :
    Measurable[poolInformation pool] (poolMarks pool) := by
  apply (@measurable_pi_iff Sample pool (fun _ => ℝ) (poolInformation pool)
    (fun _ => inferInstance) _).mpr
  intro key
  exact (comap_measurable (fun sample : Sample => sample key.val)).mono
    (le_iSup_of_le key.val (le_iSup_of_le key.property le_rfl)) le_rfl

theorem poolMarks_law (pool : Set ℕ) : sampleLaw.map (poolMarks pool) = poolLaw pool :=
  Measure.infinitePi_map_restrict' (fun _ : ℕ => uniformLaw)

theorem poolInformation_indep_complement (pool : Set ℕ) :
    Indep (poolInformation pool) (poolInformation poolᶜ) sampleLaw := by
  have hindep : iIndepFun (fun key (sample : Sample) => sample key) sampleLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => uniformLaw) (X := fun _ => id)
      (fun _ => measurable_id)
  exact indep_iSup_of_disjoint (fun key => (measurable_pi_apply key).comap_le)
    hindep disjoint_compl_right

/-- The whole unread pool retains its product law on each past event on which it
has not been queried. This is a joint statement, not merely a marginal one. -/
theorem unread_pool_joint_factor (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (pool : Set ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event)
    (poolEvent : Set (pool → ℝ)) (hpoolEvent : MeasurableSet poolEvent) :
    sampleLaw (unreadHistoryEvent policy time pool event ∩ poolMarks pool ⁻¹' poolEvent) =
      sampleLaw (unreadHistoryEvent policy time pool event) * poolLaw pool poolEvent := by
  have h := (Indep_iff _ _ sampleLaw).mp (poolInformation_indep_complement pool).symm
    (unreadHistoryEvent policy time pool event) (poolMarks pool ⁻¹' poolEvent)
    (unreadHistoryEvent_measurable_complement policy hmeas time pool event hevent)
    ((poolMarks_measurable_poolInformation pool) hpoolEvent)
  rw [← Measure.map_apply (measurable_poolMarks pool) hpoolEvent, poolMarks_law] at h
  exact h

/-- An unnormalized conditional law. It also covers history events of probability
zero without introducing a division by their probability. -/
theorem unread_pool_restrict_map (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (pool : Set ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event) :
    (sampleLaw.restrict (unreadHistoryEvent policy time pool event)).map (poolMarks pool) =
      sampleLaw (unreadHistoryEvent policy time pool event) • poolLaw pool := by
  apply Measure.ext
  intro poolEvent hpoolEvent
  rw [Measure.map_apply (measurable_poolMarks pool) hpoolEvent,
    Measure.restrict_apply ((measurable_poolMarks pool) hpoolEvent), Set.inter_comm,
    unread_pool_joint_factor policy hmeas time pool event hevent poolEvent hpoolEvent]
  rfl

theorem history_measurable_outside_unread_pool (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (pool : Set ℕ)
    (hunread : ∀ sample, poolUnread pool (history policy time sample)) :
    Measurable[poolInformation poolᶜ] (history policy time) := by
  have heq : history policy time = history policy time ∘ erasePool pool := by
    funext sample
    exact (history_erasePool_of_unread policy time pool sample (hunread sample)).symm
  rw [heq]
  exact (measurable_history policy hmeas time).comp (measurable_erasePool pool)

theorem history_indep_unread_pool (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (pool : Set ℕ)
    (hunread : ∀ sample, poolUnread pool (history policy time sample)) :
    IndepFun (history policy time) (poolMarks pool) sampleLaw := by
  apply (IndepFun_iff_Indep _ _ _).mpr
  apply indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (poolInformation_indep_complement pool).symm
      (history_measurable_outside_unread_pool policy hmeas time pool hunread).comap_le)
  exact (poolMarks_measurable_poolInformation pool).comap_le

/-- The event may select a pool using past information: after fixing its selected
label, use that label's entire deterministic pool. The statement still includes
all possible unsuccessful outcomes compatible with the selected past event. -/
theorem selected_unread_pool_joint_factor {Label : Type*} [MeasurableSpace Label]
    [MeasurableSingletonClass Label] (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (select : History time → Label) (hselect : Measurable select)
    (pools : Label → Set ℕ) (label : Label)
    (event : Set (History time)) (hevent : MeasurableSet event)
    (poolEvent : Set (pools label → ℝ)) (hpoolEvent : MeasurableSet poolEvent) :
    sampleLaw (unreadHistoryEvent policy time (pools label)
      (event ∩ select ⁻¹' {label}) ∩ poolMarks (pools label) ⁻¹' poolEvent) =
      sampleLaw (unreadHistoryEvent policy time (pools label) (event ∩ select ⁻¹' {label})) *
        poolLaw (pools label) poolEvent :=
  unread_pool_joint_factor policy hmeas time (pools label) _
    (hevent.inter (hselect (measurableSet_singleton label))) poolEvent hpoolEvent

def indexedMarks {Index : Type*} (keys : Index → ℕ) (sample : Sample) : Index → ℝ :=
  fun index => sample (keys index)

theorem measurable_indexedMarks {Index : Type*} (keys : Index → ℕ) :
    Measurable (indexedMarks keys) :=
  measurable_pi_iff.mpr (fun index => measurable_pi_apply (keys index))

theorem indexedMarks_measurable_poolInformation {Index : Type*} (keys : Index → ℕ) :
    Measurable[poolInformation (Set.range keys)] (indexedMarks keys) := by
  apply (@measurable_pi_iff Sample Index (fun _ => ℝ) (poolInformation (Set.range keys))
    (fun _ => inferInstance) _).mpr
  intro index
  exact (comap_measurable (fun sample : Sample => sample (keys index))).mono
    (le_iSup_of_le (keys index) (le_iSup_of_le ⟨index, rfl⟩ le_rfl)) le_rfl

theorem indexedMarks_law {Index : Type*} [Fintype Index] (keys : Index → ℕ)
    (hinjective : Function.Injective keys) :
    sampleLaw.map (indexedMarks keys) = Measure.pi (fun _ : Index => uniformLaw) := by
  have hindep : iIndepFun (fun key (sample : Sample) => sample key) sampleLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => uniformLaw) (X := fun _ => id)
      (fun _ => measurable_id)
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun index : Index => (measurable_pi_apply (keys index)).aemeasurable)).mp
      (hindep.precomp hinjective)
  simpa only [coordinateLaw] using h

theorem unread_indexed_pool_joint_factor {Index : Type*} [Fintype Index]
    (keys : Index → ℕ) (hinjective : Function.Injective keys) (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event)
    (poolEvent : Set (Index → ℝ)) (hpoolEvent : MeasurableSet poolEvent) :
    sampleLaw (unreadHistoryEvent policy time (Set.range keys) event ∩
      indexedMarks keys ⁻¹' poolEvent) =
      sampleLaw (unreadHistoryEvent policy time (Set.range keys) event) *
        (Measure.pi (fun _ : Index => uniformLaw)) poolEvent := by
  have h := (Indep_iff _ _ sampleLaw).mp
    (poolInformation_indep_complement (Set.range keys)).symm
    (unreadHistoryEvent policy time (Set.range keys) event) (indexedMarks keys ⁻¹' poolEvent)
    (unreadHistoryEvent_measurable_complement policy hmeas time (Set.range keys) event hevent)
    ((indexedMarks_measurable_poolInformation keys) hpoolEvent)
  rw [← Measure.map_apply (measurable_indexedMarks keys) hpoolEvent,
    indexedMarks_law keys hinjective] at h
  exact h

theorem unread_indexed_pool_restrict_map {Index : Type*} [Fintype Index]
    (keys : Index → ℕ) (hinjective : Function.Injective keys) (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event) :
    (sampleLaw.restrict (unreadHistoryEvent policy time (Set.range keys) event)).map
      (indexedMarks keys) =
      sampleLaw (unreadHistoryEvent policy time (Set.range keys) event) •
        Measure.pi (fun _ : Index => uniformLaw) := by
  apply Measure.ext
  intro poolEvent hpoolEvent
  rw [Measure.map_apply (measurable_indexedMarks keys) hpoolEvent,
    Measure.restrict_apply ((measurable_indexedMarks keys) hpoolEvent), Set.inter_comm,
    unread_indexed_pool_joint_factor keys hinjective policy hmeas time event hevent
      poolEvent hpoolEvent]
  rfl

/-- Ordinary conditioning on a positive-probability past event. The zero-event
case remains covered by `unread_pool_restrict_map`, without normalization. -/
theorem unread_pool_conditional_law (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (pool : Set ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event)
    (hpositive : sampleLaw (unreadHistoryEvent policy time pool event) ≠ 0) :
    ((sampleLaw (unreadHistoryEvent policy time pool event))⁻¹ •
      sampleLaw.restrict (unreadHistoryEvent policy time pool event)).map (poolMarks pool) =
      poolLaw pool := by
  rw [Measure.map_smul, unread_pool_restrict_map policy hmeas time pool event hevent,
    smul_smul, ENNReal.inv_mul_cancel hpositive (measure_ne_top _ _), one_smul]

/-- Full joint measure equality, allowing subsequent measurable tests to depend
on both the frozen history and all still-hidden coordinates. -/
theorem unread_pool_history_joint_law (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (pool : Set ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event) :
    (sampleLaw.restrict (unreadHistoryEvent policy time pool event)).map
      (fun sample => (history policy time sample, poolMarks pool sample)) =
      ((sampleLaw.restrict (unreadHistoryEvent policy time pool event)).map
        (history policy time)).prod (poolLaw pool) := by
  apply Measure.ext_prod
  intro pastEvent poolEvent hpastEvent hpoolEvent
  rw [Measure.map_apply ((measurable_history policy hmeas time).prodMk
    (measurable_poolMarks pool)) (hpastEvent.prod hpoolEvent),
    Measure.restrict_apply (((measurable_history policy hmeas time).prodMk
      (measurable_poolMarks pool)) (hpastEvent.prod hpoolEvent)), Measure.prod_prod,
    Measure.map_apply (measurable_history policy hmeas time) hpastEvent,
    Measure.restrict_apply ((measurable_history policy hmeas time) hpastEvent)]
  have hleft : (fun sample => (history policy time sample, poolMarks pool sample)) ⁻¹'
      (pastEvent ×ˢ poolEvent) ∩ unreadHistoryEvent policy time pool event =
        unreadHistoryEvent policy time pool (event ∩ pastEvent) ∩ poolMarks pool ⁻¹' poolEvent := by
    ext sample
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, unreadHistoryEvent,
      Set.mem_setOf_eq]
    tauto
  have hright : history policy time ⁻¹' pastEvent ∩ unreadHistoryEvent policy time pool event =
      unreadHistoryEvent policy time pool (event ∩ pastEvent) := by
    ext sample
    simp only [Set.mem_inter_iff, Set.mem_preimage, unreadHistoryEvent, Set.mem_setOf_eq]
    tauto
  rw [hleft, hright]
  exact unread_pool_joint_factor policy hmeas time pool (event ∩ pastEvent)
    (hevent.inter hpastEvent) poolEvent hpoolEvent

theorem unread_indexed_pool_history_joint_law {Index : Type*} [Fintype Index]
    (keys : Index → ℕ) (hinjective : Function.Injective keys) (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ)
    (event : Set (History time)) (hevent : MeasurableSet event) :
    (sampleLaw.restrict (unreadHistoryEvent policy time (Set.range keys) event)).map
      (fun sample => (history policy time sample, indexedMarks keys sample)) =
      ((sampleLaw.restrict (unreadHistoryEvent policy time (Set.range keys) event)).map
        (history policy time)).prod (Measure.pi (fun _ : Index => uniformLaw)) := by
  apply Measure.ext_prod
  intro pastEvent poolEvent hpastEvent hpoolEvent
  rw [Measure.map_apply ((measurable_history policy hmeas time).prodMk
    (measurable_indexedMarks keys)) (hpastEvent.prod hpoolEvent),
    Measure.restrict_apply (((measurable_history policy hmeas time).prodMk
      (measurable_indexedMarks keys)) (hpastEvent.prod hpoolEvent)), Measure.prod_prod,
    Measure.map_apply (measurable_history policy hmeas time) hpastEvent,
    Measure.restrict_apply ((measurable_history policy hmeas time) hpastEvent)]
  have hleft : (fun sample => (history policy time sample, indexedMarks keys sample)) ⁻¹'
      (pastEvent ×ˢ poolEvent) ∩ unreadHistoryEvent policy time (Set.range keys) event =
        unreadHistoryEvent policy time (Set.range keys) (event ∩ pastEvent) ∩ indexedMarks keys ⁻¹' poolEvent := by
    ext sample
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, unreadHistoryEvent,
      Set.mem_setOf_eq]
    tauto
  have hright : history policy time ⁻¹' pastEvent ∩ unreadHistoryEvent policy time (Set.range keys) event =
      unreadHistoryEvent policy time (Set.range keys) (event ∩ pastEvent) := by
    ext sample
    simp only [Set.mem_inter_iff, Set.mem_preimage, unreadHistoryEvent, Set.mem_setOf_eq]
    tauto
  rw [hleft, hright]
  exact unread_indexed_pool_joint_factor keys hinjective policy hmeas time (event ∩ pastEvent)
    (hevent.inter hpastEvent) poolEvent hpoolEvent

end
end TailPacking.AdaptiveQueries
