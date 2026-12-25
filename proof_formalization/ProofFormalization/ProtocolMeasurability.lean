import ProofFormalization.RegistryGeometry
import ProofFormalization.MeasurableJobs
import ProofFormalization.QueryMachine

/-! Natural measurable structures for the actual geometric state and persistent
job registry. Real coordinates retain their usual Borel measurable structure. -/

namespace TailPacking.ProtocolMeasurability

open MeasureTheory PackingState Scheduling

noncomputable section

def pieceCode : PieceId → ℕ
  | .primary => 0
  | .tile index => 3 * index + 1
  | .principal source => 3 * source + 2
  | .endpoint identifier => 3 * identifier + 3

theorem pieceCode_injective : Function.Injective pieceCode := by
  intro left right heq
  cases left <;> cases right <;> simp only [pieceCode] at heq <;> first | omega | congr 1 <;> omega

instance pieceId_countable : Countable PieceId := Function.Injective.countable pieceCode_injective
instance pieceId_measurableSpace : MeasurableSpace PieceId := ⊤
instance pieceFinset_measurableSpace : MeasurableSpace (Finset PieceId) := ⊤
instance natFinset_measurableSpace : MeasurableSpace (Finset ℕ) := ⊤
instance assignment_measurableSpace : MeasurableSpace (Option (Finset ℕ)) := ⊤

def rectangleCoordinates (rectangle : Rectangle) : ℝ × ℝ × ℝ × ℝ :=
  (rectangle.x, rectangle.y, rectangle.width, rectangle.height)

instance rectangle_measurableSpace : MeasurableSpace Rectangle :=
  MeasurableSpace.comap rectangleCoordinates inferInstance

theorem measurable_rectangleCoordinates : Measurable rectangleCoordinates := comap_measurable _
theorem measurable_rectangle_x : Measurable Rectangle.x := measurable_rectangleCoordinates.fst
theorem measurable_rectangle_y : Measurable Rectangle.y := measurable_rectangleCoordinates.snd.fst
theorem measurable_rectangle_width : Measurable Rectangle.width := measurable_rectangleCoordinates.snd.snd.fst
theorem measurable_rectangle_height : Measurable Rectangle.height := measurable_rectangleCoordinates.snd.snd.snd

theorem measurable_rectangle_mk {Input : Type*} [MeasurableSpace Input]
    (x y width height : Input → ℝ) (hw : ∀ input, 0 ≤ width input) (hh : ∀ input, 0 ≤ height input)
    (hx : Measurable x) (hy : Measurable y) (hwidth : Measurable width) (hheight : Measurable height) :
    Measurable (fun input => Rectangle.mk (x input) (y input) (width input) (height input)
      (hw input) (hh input)) := by
  apply measurable_comap_iff.mpr
  exact hx.prodMk (hy.prodMk (hwidth.prodMk hheight))

theorem measurable_rectangle_shortSide : Measurable Rectangle.shortSide :=
  measurable_rectangle_width.min measurable_rectangle_height

theorem measurable_rectangle_longSide : Measurable Rectangle.longSide :=
  measurable_rectangle_width.max measurable_rectangle_height

theorem measurable_rectangle_area : Measurable Rectangle.area :=
  measurable_rectangle_width.mul measurable_rectangle_height

def stateCoordinates (state : State) : Finset PieceId × (PieceId → Rectangle) :=
  (state.active, state.rectangles)

instance state_measurableSpace : MeasurableSpace State := MeasurableSpace.comap stateCoordinates inferInstance

theorem measurable_stateCoordinates : Measurable stateCoordinates := comap_measurable _
theorem measurable_state_active : Measurable State.active := measurable_stateCoordinates.fst
theorem measurable_state_rectangles : Measurable State.rectangles := measurable_stateCoordinates.snd

theorem measurable_state_mk {Input : Type*} [MeasurableSpace Input]
    (active : Input → Finset PieceId) (rectangles : Input → PieceId → Rectangle)
    (hactive : Measurable active) (hrectangles : Measurable rectangles) :
    Measurable (fun input => State.mk (active input) (rectangles input)) := by
  apply measurable_comap_iff.mpr
  exact hactive.prodMk hrectangles

def jobCoordinates (job : JobRecord) : ℝ × ℝ × ℕ × Option (Finset ℕ) × Bool :=
  (job.width, job.height, job.created, job.assignment, job.started)

instance jobRecord_measurableSpace : MeasurableSpace JobRecord := MeasurableSpace.comap jobCoordinates inferInstance

theorem measurable_jobCoordinates : Measurable jobCoordinates := comap_measurable _
theorem measurable_job_width : Measurable JobRecord.width := measurable_jobCoordinates.fst
theorem measurable_job_height : Measurable JobRecord.height := measurable_jobCoordinates.snd.fst
theorem measurable_job_created : Measurable JobRecord.created := measurable_jobCoordinates.snd.snd.fst
theorem measurable_job_assignment : Measurable JobRecord.assignment := measurable_jobCoordinates.snd.snd.snd.fst
theorem measurable_job_started : Measurable JobRecord.started := measurable_jobCoordinates.snd.snd.snd.snd

theorem measurable_job_mk {Input : Type*} [MeasurableSpace Input]
    (width height : Input → ℝ) (created : Input → ℕ)
    (assignment : Input → Option (Finset ℕ)) (started : Input → Bool)
    (hw : Measurable width) (hh : Measurable height) (hc : Measurable created)
    (ha : Measurable assignment) (hs : Measurable started) :
    Measurable (fun input => JobRecord.mk (width input) (height input) (created input)
      (assignment input) (started input)) := by
  apply measurable_comap_iff.mpr
  exact hw.prodMk (hh.prodMk (hc.prodMk (ha.prodMk hs)))

def registryCoordinates (registry : Registry) : Finset PieceId × (PieceId → JobRecord) :=
  (registry.registered, registry.records)

instance registry_measurableSpace : MeasurableSpace Registry := MeasurableSpace.comap registryCoordinates inferInstance

theorem measurable_registryCoordinates : Measurable registryCoordinates := comap_measurable _
theorem measurable_registry_registered : Measurable Registry.registered := measurable_registryCoordinates.fst
theorem measurable_registry_records : Measurable Registry.records := measurable_registryCoordinates.snd

theorem measurable_registry_mk {Input : Type*} [MeasurableSpace Input]
    (registered : Input → Finset PieceId) (records : Input → PieceId → JobRecord)
    (hregistered : Measurable registered) (hrecords : Measurable records) :
    Measurable (fun input => Registry.mk (registered input) (records input)) := by
  apply measurable_comap_iff.mpr
  exact hregistered.prodMk hrecords

/-- The set of summation indices may itself depend measurably on the state. -/
theorem measurable_dynamic_finset_sum {Input Key : Type*} [MeasurableSpace Input] [Countable Key]
    [MeasurableSpace (Finset Key)] [MeasurableSingletonClass (Finset Key)]
    (indices : Input → Finset Key) (value : Key → Input → ℝ)
    (hindices : Measurable indices) (hvalue : ∀ key, Measurable (value key)) :
    Measurable (fun input => ∑ key ∈ indices input, value key input) := by
  have hsum : Measurable (fun pair : Finset Key × Input => ∑ key ∈ pair.1, value key pair.2) :=
    measurable_from_prod_countable_right (fun keys => keys.measurable_sum (fun key _ => hvalue key))
  exact hsum.comp (hindices.prodMk measurable_id)

theorem measurable_dynamic_update {Input Key Value : Type*} [MeasurableSpace Input]
    [MeasurableSpace Key] [MeasurableSingletonClass Key] [DecidableEq Key] [MeasurableSpace Value]
    (key : Input → Key) (values : Input → Key → Value) (replacement : Input → Value)
    (hkey : Measurable key) (hvalues : Measurable values) (hreplacement : Measurable replacement) :
    Measurable (fun input => Function.update (values input) (key input) (replacement input)) := by
  apply measurable_pi_iff.mpr
  intro index
  have htest : MeasurableSet {input | index = key input} := by
    have h := hkey (measurableSet_singleton index)
    change MeasurableSet {input | key input = index} at h
    simpa only [eq_comm] using h
  simpa only [Function.update_apply] using
    (Measurable.ite htest hreplacement ((measurable_pi_apply index).comp hvalues))

theorem measurable_fixed_finset_filter {Input Key : Type*} [MeasurableSpace Input]
    [Countable Key] [DecidableEq Key] [MeasurableSpace (Finset Key)]
    [MeasurableSingletonClass (Finset Key)] (indices : Finset Key)
    (predicate : Key → Input → Prop) [∀ input, DecidablePred (fun key => predicate key input)]
    (hpredicate : ∀ key, MeasurableSet {input | predicate key input}) :
    Measurable (fun input => indices.filter (fun key => predicate key input)) := by
  induction indices using Finset.induction_on with
  | empty => simpa only [Finset.filter_empty] using (measurable_const :
      Measurable (fun _ : Input => (∅ : Finset Key)))
  | @insert key indices hnotmem ih =>
      simp only [Finset.filter_insert]
      exact Measurable.ite (hpredicate key) (Measurable.of_discrete.comp ih) ih

theorem measurable_dynamic_finset_filter {Input Key : Type*} [MeasurableSpace Input]
    [Countable Key] [DecidableEq Key] [MeasurableSpace (Finset Key)]
    [MeasurableSingletonClass (Finset Key)] (indices : Input → Finset Key)
    (predicate : Key → Input → Prop) [∀ input, DecidablePred (fun key => predicate key input)]
    (hindices : Measurable indices)
    (hpredicate : ∀ key, MeasurableSet {input | predicate key input}) :
    Measurable (fun input => (indices input).filter (fun key => predicate key input)) := by
  have h : Measurable (fun pair : Finset Key × Input =>
      pair.1.filter (fun key => predicate key pair.2)) :=
    measurable_from_prod_countable_right (fun fixed =>
      measurable_fixed_finset_filter fixed predicate hpredicate)
  exact h.comp (hindices.prodMk measurable_id)

theorem measurable_dynamic_evaluation {Input Key Value : Type*} [MeasurableSpace Input]
    [Countable Key] [MeasurableSpace Key] [MeasurableSingletonClass Key] [MeasurableSpace Value]
    (key : Input → Key) (values : Input → Key → Value)
    (hkey : Measurable key) (hvalues : Measurable values) :
    Measurable (fun input => values input (key input)) :=
  (measurable_from_prod_countable_right
    (f := fun pair : Key × (Key → Value) => pair.2 pair.1)
    (fun key => measurable_pi_apply key)).comp (hkey.prodMk hvalues)

theorem measurable_job_activate : Measurable JobRecord.activate :=
  measurable_job_mk _ _ _ _ _ measurable_job_width measurable_job_height measurable_job_created
    measurable_job_assignment measurable_const

theorem measurable_job_assign : Measurable (fun input : JobRecord × Finset ℕ =>
    input.1.assign input.2) :=
  measurable_job_mk _ _ _ _ _ (measurable_job_width.comp measurable_fst)
    (measurable_job_height.comp measurable_fst) (measurable_job_created.comp measurable_fst)
    (Measurable.of_discrete.comp measurable_snd) (measurable_job_started.comp measurable_fst)

theorem measurable_job_fresh : Measurable (fun input : Rectangle × ℕ =>
    JobRecord.fresh input.1 input.2) :=
  measurable_job_mk _ _ _ _ _ (measurable_rectangle_longSide.comp measurable_fst)
    (measurable_rectangle_shortSide.comp measurable_fst) measurable_snd measurable_const measurable_const

theorem measurable_job_demand : Measurable JobRecord.demand :=
  Jobs.measurable_jobDemand.comp (measurable_job_width.prodMk measurable_job_height)

theorem measurable_registry_activate : Measurable (fun input : Registry × PieceId =>
    input.1.activate input.2) := by
  apply measurable_registry_mk
  · exact measurable_registry_registered.comp measurable_fst
  · apply measurable_dynamic_update
    · exact measurable_snd
    · exact measurable_registry_records.comp measurable_fst
    · exact measurable_job_activate.comp (measurable_dynamic_evaluation _ _ measurable_snd
        (measurable_registry_records.comp measurable_fst))

theorem measurable_registry_extend :
    Measurable (fun input : Registry × Finset PieceId × (PieceId → JobRecord) =>
      input.1.extend input.2.1 input.2.2) := by
  apply measurable_registry_mk
  · have hdiscrete : Measurable (fun pair : Finset PieceId × Finset PieceId => pair.1 ∪ pair.2) :=
      Measurable.of_discrete
    exact hdiscrete.comp ((measurable_registry_registered.comp measurable_fst).prodMk measurable_snd.fst)
  · apply measurable_pi_iff.mpr
    intro key
    have htest : MeasurableSet {input : Registry × Finset PieceId × (PieceId → JobRecord) |
        key ∈ input.2.1} :=
      measurable_snd.fst ((Set.to_countable {indices : Finset PieceId | key ∈ indices}).measurableSet)
    exact Measurable.ite htest ((measurable_pi_apply key).comp measurable_snd.snd)
      ((measurable_pi_apply key).comp (measurable_registry_records.comp measurable_fst))

theorem measurable_registry_newGeometryKeys : Measurable (fun input : Registry × State =>
    input.1.newGeometryKeys input.2) := by
  classical
  have hdiscrete : Measurable (fun pair : Finset PieceId × Finset PieceId =>
      pair.2.filter PieceId.IsJob \ pair.1) := Measurable.of_discrete
  exact hdiscrete.comp ((measurable_registry_registered.comp measurable_fst).prodMk
    (measurable_state_active.comp measurable_snd))

theorem measurable_registry_registerGeometry :
    Measurable (fun input : Registry × State × ℕ => input.1.registerGeometry input.2.1 input.2.2) := by
  have hkeys : Measurable (fun input : Registry × State × ℕ => input.1.newGeometryKeys input.2.1) :=
    measurable_registry_newGeometryKeys.comp (measurable_fst.prodMk measurable_snd.fst)
  have hrecords : Measurable (fun input : Registry × State × ℕ =>
      fun key => JobRecord.fresh (input.2.1.rectangles key) input.2.2) :=
    measurable_pi_iff.mpr (fun key => measurable_job_fresh.comp
      (((measurable_pi_apply key).comp (measurable_state_rectangles.comp measurable_snd.fst)).prodMk
        measurable_snd.snd))
  exact measurable_registry_extend.comp (measurable_fst.prodMk (hkeys.prodMk hrecords))

theorem measurable_principalLoad (N : ℕ) : Measurable (fun registry : Registry => registry.principalLoad N) := by
  apply measurable_dynamic_finset_sum _ _ measurable_registry_registered
  intro key
  cases key with
  | principal source =>
      exact (Jobs.measurable_fractionalLoad N).comp
        ((measurable_job_width.comp ((measurable_pi_apply (PieceId.principal source)).comp
          measurable_registry_records)).prodMk
        (measurable_job_height.comp ((measurable_pi_apply (PieceId.principal source)).comp
          measurable_registry_records)))
  | primary => exact measurable_const
  | tile index => exact measurable_const
  | endpoint identifier => exact measurable_const

theorem measurable_endpointLoad (N : ℕ) : Measurable (fun registry : Registry => registry.endpointLoad N) := by
  apply measurable_dynamic_finset_sum _ _ measurable_registry_registered
  intro key
  cases key with
  | endpoint identifier =>
      exact (Jobs.measurable_fractionalLoad N).comp
        ((measurable_job_width.comp ((measurable_pi_apply (PieceId.endpoint identifier)).comp
          measurable_registry_records)).prodMk
        (measurable_job_height.comp ((measurable_pi_apply (PieceId.endpoint identifier)).comp
          measurable_registry_records)))
  | primary => exact measurable_const
  | tile index => exact measurable_const
  | principal source => exact measurable_const

theorem rectangleCoordinates_injective : Function.Injective rectangleCoordinates := by
  intro left right heq
  cases left
  cases right
  simp only [rectangleCoordinates, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  rfl

theorem stateCoordinates_injective : Function.Injective stateCoordinates := by
  intro left right heq
  cases left
  cases right
  simp only [stateCoordinates, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rfl

theorem jobCoordinates_injective : Function.Injective jobCoordinates := by
  intro left right heq
  cases left
  cases right
  simp only [jobCoordinates, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
  rfl

theorem registryCoordinates_injective : Function.Injective registryCoordinates := by
  intro left right heq
  cases left
  cases right
  simp only [registryCoordinates, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rfl

theorem measurable_principalLoad_joint :
    Measurable (fun input : ℕ × Registry => input.2.principalLoad input.1) :=
  measurable_from_prod_countable_right measurable_principalLoad

theorem measurable_endpointLoad_joint :
    Measurable (fun input : ℕ × Registry => input.2.endpointLoad input.1) :=
  measurable_from_prod_countable_right measurable_endpointLoad

theorem measurable_state_initial : Measurable (fun side : {side : ℝ // 0 ≤ side} =>
    State.initial side.val side.property) := by
  apply measurable_state_mk
  · exact measurable_const
  · apply measurable_pi_iff.mpr
    intro key
    exact measurable_rectangle_mk _ _ _ _ (fun side => side.property) (fun side => side.property)
      measurable_const measurable_const measurable_subtype_coe measurable_subtype_coe

theorem measurable_state_refine :
    Measurable (fun input : State × PieceId × Finset PieceId × (PieceId → Rectangle) =>
      input.1.refine input.2.1 input.2.2.1 input.2.2.2) := by
  apply measurable_state_mk
  · have hdiscrete : Measurable (fun input : Finset PieceId × PieceId × Finset PieceId =>
        input.1.erase input.2.1 ∪ input.2.2) := Measurable.of_discrete
    exact hdiscrete.comp ((measurable_state_active.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  · apply measurable_pi_iff.mpr
    intro key
    have htest : MeasurableSet {input : State × PieceId × Finset PieceId × (PieceId → Rectangle) |
        key ∈ input.2.2.1} :=
      measurable_snd.snd.fst ((Set.to_countable {indices : Finset PieceId | key ∈ indices}).measurableSet)
    exact Measurable.ite htest ((measurable_pi_apply key).comp measurable_snd.snd.snd)
      ((measurable_pi_apply key).comp (measurable_state_rectangles.comp measurable_fst))

attribute [fun_prop] measurable_rectangle_x measurable_rectangle_y measurable_rectangle_width
  measurable_rectangle_height measurable_rectangle_mk measurable_rectangle_shortSide
  measurable_rectangle_longSide measurable_rectangle_area measurable_state_active
  measurable_state_rectangles measurable_state_mk measurable_job_width measurable_job_height
  measurable_job_created measurable_job_assignment measurable_job_started measurable_job_mk
  measurable_registry_registered measurable_registry_records measurable_registry_mk
  measurable_job_activate measurable_job_assign measurable_job_fresh measurable_job_demand
  measurable_registry_activate measurable_registry_extend measurable_registry_newGeometryKeys
  measurable_registry_registerGeometry measurable_principalLoad measurable_endpointLoad
  measurable_principalLoad_joint measurable_endpointLoad_joint measurable_state_initial
  measurable_state_refine

end
end TailPacking.ProtocolMeasurability
