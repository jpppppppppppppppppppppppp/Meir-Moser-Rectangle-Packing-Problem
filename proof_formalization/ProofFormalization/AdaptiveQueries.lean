import ProofFormalization.Quotas

/-!
# Fresh marks selected by an adaptive nonrepeating query policy

The underlying random object is the actual countable product of uniform marks.
No independence or conditional-law assumption is imposed on the adaptively
selected next mark. Freshness follows by erasing its as-yet unread coordinate.
-/

namespace TailPacking.AdaptiveQueries

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

abbrev Sample := ℕ → ℝ
abbrev History (time : ℕ) := Fin time → ℕ × ℝ
abbrev Policy := (time : ℕ) → History time → ℕ

def uniformLaw : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

instance uniformLaw_probability : IsProbabilityMeasure uniformLaw :=
  Quotas.unitInterval_probability

def sampleLaw : Measure Sample := Measure.infinitePi (fun _ : ℕ => uniformLaw)

instance sampleLaw_probability : IsProbabilityMeasure sampleLaw := by
  unfold sampleLaw
  infer_instance

def history (policy : Policy) : (time : ℕ) → Sample → History time
  | 0, _ => Fin.elim0
  | time + 1, sample =>
      let previous := history policy time sample
      let key := policy time previous
      Fin.snoc previous (key, sample key)

def nextKey (policy : Policy) (time : ℕ) (sample : Sample) : ℕ :=
  policy time (history policy time sample)

def nextMark (policy : Policy) (time : ℕ) (sample : Sample) : ℝ :=
  sample (nextKey policy time sample)

theorem history_castSucc (policy : Policy) (time : ℕ) (sample : Sample) (index : Fin time) :
    history policy (time + 1) sample index.castSucc = history policy time sample index := by
  simp [history, Fin.snoc_castSucc]

theorem history_last (policy : Policy) (time : ℕ) (sample : Sample) :
    history policy (time + 1) sample (Fin.last time) =
      (nextKey policy time sample, nextMark policy time sample) := by
  simp [history, nextKey, nextMark, Fin.snoc_last]

theorem measurable_dynamic_coordinate {Source : Type*} [MeasurableSpace Source]
    (sample : Source → Sample) (key : Source → ℕ)
    (hsample : Measurable sample) (hkey : Measurable key) :
    Measurable (fun source => sample source (key source)) :=
  (measurable_from_prod_countable_right
    (f := fun pair : ℕ × Sample => pair.2 pair.1)
    (fun index : ℕ => measurable_pi_apply index)).comp (hkey.prodMk hsample)

theorem measurable_history (policy : Policy) (hmeas : ∀ time, Measurable (policy time))
    (time : ℕ) : Measurable (history policy time) := by
  induction time with
  | zero => exact measurable_pi_iff.mpr (fun index => Fin.elim0 index)
  | succ time ih =>
      have hkey : Measurable (nextKey policy time) := (hmeas time).comp ih
      have hmark : Measurable (nextMark policy time) :=
        measurable_dynamic_coordinate id (nextKey policy time) measurable_id hkey
      apply measurable_pi_iff.mpr
      intro index
      induction index using Fin.lastCases with
      | last => simpa only [history_last] using hkey.prodMk hmark
      | cast index => simpa only [history_castSucc] using (measurable_pi_apply index).comp ih

theorem measurable_nextKey (policy : Policy) (hmeas : ∀ time, Measurable (policy time))
    (time : ℕ) : Measurable (nextKey policy time) :=
  (hmeas time).comp (measurable_history policy hmeas time)

theorem measurable_nextMark (policy : Policy) (hmeas : ∀ time, Measurable (policy time))
    (time : ℕ) : Measurable (nextMark policy time) :=
  measurable_dynamic_coordinate id (nextKey policy time) measurable_id
    (measurable_nextKey policy hmeas time)

/-- Altering a coordinate not yet read leaves the entire transcript,
including all past query keys, unchanged. This is a deterministic theorem. -/
theorem history_update_of_unread (policy : Policy) (time : ℕ) (sample : Sample)
    (key : ℕ) (replacement : ℝ)
    (hunread : ∀ index : Fin time, (history policy time sample index).1 ≠ key) :
    history policy time (Function.update sample key replacement) = history policy time sample := by
  induction time with
  | zero => rfl
  | succ time ih =>
      have hprevious : ∀ index : Fin time, (history policy time sample index).1 ≠ key := by
        intro index
        simpa only [history_castSucc] using hunread index.castSucc
      have hkey : nextKey policy time sample ≠ key := by
        simpa only [history_last] using hunread (Fin.last time)
      have hhistory := ih hprevious
      unfold history
      dsimp only
      rw [hhistory]
      congr 1
      exact Prod.ext rfl (Function.update_of_ne hkey _ _)

def FreshAt (policy : Policy) (time : ℕ) : Prop :=
  ∀ sample index, (history policy time sample index).1 ≠ nextKey policy time sample

/-- On an outcome selecting `key` next, that coordinate can be overwritten
without changing either the transcript or the next selected key. -/
theorem history_update_of_nextKey (policy : Policy) (time : ℕ) (hfresh : FreshAt policy time)
    (sample : Sample) (key : ℕ) (replacement : ℝ) (hkey : nextKey policy time sample = key) :
    history policy time (Function.update sample key replacement) = history policy time sample ∧
      nextKey policy time (Function.update sample key replacement) = key := by
  have hhistory := history_update_of_unread policy time sample key replacement
    (fun index => by rw [← hkey]; exact hfresh sample index)
  refine ⟨hhistory, ?_⟩
  unfold nextKey at hkey ⊢
  rw [hhistory, hkey]

def allExcept (key : ℕ) : MeasurableSpace Sample :=
  ⨆ (index : ℕ) (_ : index ≠ key), MeasurableSpace.comap (fun sample : Sample => sample index)
    (inferInstance : MeasurableSpace ℝ)

theorem allExcept_le (key : ℕ) : allExcept key ≤ (inferInstance : MeasurableSpace Sample) :=
  iSup_le fun index => iSup_le fun _ => (measurable_pi_apply index).comap_le

theorem measurable_eraseCoordinate (key : ℕ) :
    Measurable[allExcept key] (fun sample : Sample => Function.update sample key (0 : ℝ)) := by
  apply (@measurable_pi_iff Sample ℕ (fun _ => ℝ) (allExcept key) (fun _ => inferInstance) _).mpr
  intro index
  by_cases hindex : index = key
  · subst index
    simpa only [Function.update_self] using (measurable_const : Measurable[allExcept key]
      (fun _ : Sample => (0 : ℝ)))
  · have hcoord : Measurable[allExcept key] (fun sample : Sample => sample index) :=
      (comap_measurable (fun sample : Sample => sample index)).mono
        (le_iSup_of_le index (le_iSup_of_le hindex le_rfl)) le_rfl
    simpa only [Function.update_of_ne hindex] using hcoord

def selectionEvent (policy : Policy) (time key : ℕ) (event : Set (History time)) : Set Sample :=
  {sample | nextKey policy time sample = key ∧ history policy time sample ∈ event}

theorem measurableSet_selectionEvent (policy : Policy) (hmeas : ∀ time, Measurable (policy time))
    (time key : ℕ) (event : Set (History time)) (hevent : MeasurableSet event) :
    MeasurableSet (selectionEvent policy time key event) :=
  ((measurable_nextKey policy hmeas time) (measurableSet_singleton key)).inter
    ((measurable_history policy hmeas time) hevent)

theorem selectionEvent_erase_iff (policy : Policy) (time : ℕ) (hfresh : FreshAt policy time)
    (key : ℕ) (event : Set (History time)) (sample : Sample) :
    Function.update sample key (0 : ℝ) ∈ selectionEvent policy time key event ↔
      sample ∈ selectionEvent policy time key event := by
  constructor
  · intro hselected
    obtain ⟨hhistory, hkey⟩ := history_update_of_nextKey policy time hfresh
      (Function.update sample key 0) key (sample key) hselected.1
    have hrestore : Function.update (Function.update sample key (0 : ℝ)) key (sample key) = sample := by
      funext index
      by_cases hindex : index = key
      · subst index
        simp
      · simp [Function.update_of_ne hindex]
    rw [hrestore] at hhistory hkey
    exact ⟨hkey, by rw [hhistory]; exact hselected.2⟩
  · intro hselected
    obtain ⟨hhistory, hkey⟩ := history_update_of_nextKey policy time hfresh sample key 0 hselected.1
    exact ⟨hkey, by rw [hhistory]; exact hselected.2⟩

/-- Selection of an unused key, together with any past event, can be tested
without looking at that key's coordinate. This is the locality step. -/
theorem selectionEvent_measurable_allExcept (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (hfresh : FreshAt policy time)
    (key : ℕ) (event : Set (History time)) (hevent : MeasurableSet event) :
    MeasurableSet[allExcept key] (selectionEvent policy time key event) := by
  have heq : selectionEvent policy time key event =
      (fun sample : Sample => Function.update sample key (0 : ℝ)) ⁻¹'
        selectionEvent policy time key event := by
    ext sample
    exact (selectionEvent_erase_iff policy time hfresh key event sample).symm
  rw [heq]
  exact (measurable_eraseCoordinate key)
    (measurableSet_selectionEvent policy hmeas time key event hevent)

theorem coordinateLaw (key : ℕ) : sampleLaw.map (fun sample : Sample => sample key) = uniformLaw :=
  Measure.infinitePi_map_eval (fun _ : ℕ => uniformLaw) key

theorem coordinate_indep_allExcept (key : ℕ) :
    Indep (MeasurableSpace.comap (fun sample : Sample => sample key)
      (inferInstance : MeasurableSpace ℝ)) (allExcept key) sampleLaw := by
  have hindep : iIndepFun (fun key (sample : Sample) => sample key) sampleLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => uniformLaw) (X := fun _ => id)
      (fun _ => measurable_id)
  have hdisjoint : Disjoint ({key} : Set ℕ) {index | index ≠ key} := by simp
  have h := indep_iSup_of_disjoint (fun index => (measurable_pi_apply index).comap_le)
    hindep hdisjoint
  rw [iSup_singleton] at h
  exact h

theorem selectionEvent_mark_factor (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (hfresh : FreshAt policy time)
    (key : ℕ) (event : Set (History time)) (hevent : MeasurableSet event)
    (markEvent : Set ℝ) (hmarkEvent : MeasurableSet markEvent) :
    sampleLaw (selectionEvent policy time key event ∩ (fun sample : Sample => sample key) ⁻¹' markEvent) =
      sampleLaw (selectionEvent policy time key event) * uniformLaw markEvent := by
  have h := (Indep_iff _ _ sampleLaw).mp (coordinate_indep_allExcept key).symm
    (selectionEvent policy time key event) ((fun sample : Sample => sample key) ⁻¹' markEvent)
    (selectionEvent_measurable_allExcept policy hmeas time hfresh key event hevent)
    ((comap_measurable (fun sample : Sample => sample key)) hmarkEvent)
  rw [← Measure.map_apply (measurable_pi_apply key) hmarkEvent, coordinateLaw] at h
  exact h

theorem selectionEvent_pairwiseDisjoint (policy : Policy) (time : ℕ) (event : Set (History time)) :
    Pairwise (Function.onFun Disjoint (fun key => selectionEvent policy time key event)) := by
  intro first second hne
  apply Set.disjoint_left.mpr
  intro sample hfirst hsecond
  exact hne (hfirst.1.symm.trans hsecond.1)

theorem selectionEvent_iUnion (policy : Policy) (time : ℕ) (event : Set (History time)) :
    (⋃ key : ℕ, selectionEvent policy time key event) = history policy time ⁻¹' event := by
  ext sample
  constructor
  · intro hsample
    obtain ⟨key, hkey⟩ := Set.mem_iUnion.mp hsample
    exact hkey.2
  · intro hsample
    exact Set.mem_iUnion.mpr ⟨nextKey policy time sample, rfl, hsample⟩

theorem selectedMark_iUnion (policy : Policy) (time : ℕ)
    (event : Set (History time)) (markEvent : Set ℝ) :
    (⋃ key : ℕ, selectionEvent policy time key event ∩
      (fun sample : Sample => sample key) ⁻¹' markEvent) =
        history policy time ⁻¹' event ∩ nextMark policy time ⁻¹' markEvent := by
  ext sample
  constructor
  · intro hsample
    obtain ⟨key, hkey, hmark⟩ := Set.mem_iUnion.mp hsample
    refine ⟨hkey.2, ?_⟩
    change sample (nextKey policy time sample) ∈ markEvent
    rwa [hkey.1]
  · rintro ⟨hevent, hmark⟩
    exact Set.mem_iUnion.mpr ⟨nextKey policy time sample, ⟨rfl, hevent⟩, hmark⟩

/-- The fresh coordinate factors against every measurable event of the
entire transcript, including all previously selected keys. -/
theorem history_nextMark_factor (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (hfresh : FreshAt policy time)
    (event : Set (History time)) (hevent : MeasurableSet event)
    (markEvent : Set ℝ) (hmarkEvent : MeasurableSet markEvent) :
    sampleLaw (history policy time ⁻¹' event ∩ nextMark policy time ⁻¹' markEvent) =
      sampleLaw (history policy time ⁻¹' event) * uniformLaw markEvent := by
  have hdisjoint := selectionEvent_pairwiseDisjoint policy time event
  have hdisjointInter : Pairwise (Function.onFun Disjoint (fun key =>
      selectionEvent policy time key event ∩ (fun sample : Sample => sample key) ⁻¹' markEvent)) := by
    intro first second hne
    exact (hdisjoint hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [← selectedMark_iUnion, measure_iUnion hdisjointInter
    (fun key => (measurableSet_selectionEvent policy hmeas time key event hevent).inter
      ((measurable_pi_apply key) hmarkEvent))]
  simp_rw [selectionEvent_mark_factor policy hmeas time hfresh _ event hevent markEvent hmarkEvent]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisjoint
    (fun key => measurableSet_selectionEvent policy hmeas time key event hevent), selectionEvent_iUnion]

theorem nextMark_uniformLaw (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (hfresh : FreshAt policy time) :
    sampleLaw.map (nextMark policy time) = uniformLaw := by
  apply Measure.ext
  intro markEvent hmarkEvent
  rw [Measure.map_apply (measurable_nextMark policy hmeas time) hmarkEvent]
  have h := history_nextMark_factor policy hmeas time hfresh Set.univ MeasurableSet.univ
    markEvent hmarkEvent
  simpa only [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] using h

theorem history_indep_nextMark (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (hfresh : FreshAt policy time) :
    IndepFun (history policy time) (nextMark policy time) sampleLaw := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro event markEvent hevent hmarkEvent
  rw [history_nextMark_factor policy hmeas time hfresh event hevent markEvent hmarkEvent,
    ← Measure.map_apply (measurable_nextMark policy hmeas time) hmarkEvent,
    nextMark_uniformLaw policy hmeas time hfresh]

theorem history_comap_step (policy : Policy) (time : ℕ) :
    (inferInstance : MeasurableSpace (History time)).comap (history policy time) ≤
      (inferInstance : MeasurableSpace (History (time + 1))).comap (history policy (time + 1)) := by
  let truncate := fun recorded : History (time + 1) => fun index : Fin time => recorded index.castSucc
  have htruncate : Measurable truncate :=
    measurable_pi_iff.mpr (fun index => measurable_pi_apply index.castSucc)
  have hcomp := htruncate.comp (comap_measurable (history policy (time + 1)))
  have heq : truncate ∘ history policy (time + 1) = history policy time := by
    funext sample index
    exact history_castSucc policy time sample index
  rw [heq] at hcomp
  exact hcomp.comap_le

/-- The exact information of the transcript, forming the filtration to
which adaptive conditional-expectation theorems can be applied. -/
def historyFiltration (policy : Policy) (hmeas : ∀ time, Measurable (policy time)) :
    Filtration ℕ (inferInstance : MeasurableSpace Sample) where
  seq time := (inferInstance : MeasurableSpace (History time)).comap (history policy time)
  mono' := monotone_nat_of_le_succ (history_comap_step policy)
  le' time := (measurable_history policy hmeas time).comap_le

theorem nextKey_predictable (policy : Policy) (hmeas : ∀ time, Measurable (policy time))
    (time : ℕ) : Measurable[historyFiltration policy hmeas time] (nextKey policy time) :=
  (hmeas time).comp (comap_measurable (history policy time))

theorem nextMark_adapted (policy : Policy) (hmeas : ∀ time, Measurable (policy time))
    (time : ℕ) : Measurable[historyFiltration policy hmeas (time + 1)] (nextMark policy time) := by
  have h := ((measurable_pi_apply (Fin.last time)).comp
    (comap_measurable (history policy (time + 1)))).snd
  simpa only [Function.comp_apply, history_last] using h

theorem nextMark_indep_historyInformation (policy : Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time : ℕ) (hfresh : FreshAt policy time) :
    Indep (historyFiltration policy hmeas time)
      ((inferInstance : MeasurableSpace ℝ).comap (nextMark policy time)) sampleLaw :=
  (IndepFun_iff_Indep _ _ _).mp (history_indep_nextMark policy hmeas time hfresh)

end

end TailPacking.AdaptiveQueries
