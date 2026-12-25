import ProofFormalization.JobGeometry
import ProofFormalization.CausalBounds
import ProofFormalization.PrimaryAreaBounds

/-!
# Persistent reservation records and delayed geometric activation

Records remain in the reservation ledger after activation. A separate flag
determines whether the corresponding parent can still occur in the geometric
ledger. Deadlines are checked even for jobs not yet assigned any index.
-/

namespace TailPacking.Scheduling

open Set PackingState

noncomputable section

structure JobRecord where
  width : ℝ
  height : ℝ
  created : ℕ
  assignment : Option (Finset ℕ)
  started : Bool

namespace JobRecord

def demand (job : JobRecord) : ℕ := Jobs.jobDemand job.width job.height

def Valid (job : JobRecord) : Prop :=
  0 < job.height ∧ job.height ≤ job.width ∧ 0 < job.demand ∧
    (Windows.admissible job.height).Nonempty ∧
    match job.assignment with
    | none => True
    | some indices => indices.card = job.demand ∧ (↑indices : Set ℕ) ⊆ Windows.admissible job.height

/-- A non-started assigned job has no assigned index before the current
cursor. A non-assigned job cannot remain after its window's first index. -/
def PendingAt (job : JobRecord) (N : ℕ) : Prop :=
  job.started = false ∧
    match job.assignment with
    | none => N ≤ Jobs.windowFirst job.height
    | some indices => ∀ i ∈ indices, N ≤ i

def assign (job : JobRecord) (indices : Finset ℕ) : JobRecord :=
  { job with assignment := some indices }

def activate (job : JobRecord) : JobRecord := { job with started := true }

theorem activate_preserves_load (job : JobRecord) (N : ℕ) :
    Jobs.fractionalLoad N job.activate.width job.activate.height =
      Jobs.fractionalLoad N job.width job.height := rfl

theorem assign_preserves_load (job : JobRecord) (indices : Finset ℕ) (N : ℕ) :
    Jobs.fractionalLoad N (job.assign indices).width (job.assign indices).height =
      Jobs.fractionalLoad N job.width job.height := rfl

theorem assign_valid {job : JobRecord} (h : job.Valid) (indices : Finset ℕ)
    (hcard : indices.card = job.demand) (hwindow : (↑indices : Set ℕ) ⊆ Windows.admissible job.height) :
    (job.assign indices).Valid := by
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hcard, hwindow⟩

theorem activate_valid {job : JobRecord} (h : job.Valid) : job.activate.Valid := h

theorem waiting_height_bound {job : JobRecord} (h : job.Valid) {N : ℕ}
    (hN : 1 ≤ N) (hpending : job.PendingAt N) :
    job.height ≤ Windows.windowFunction (11 / 10) N := by
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i, hi, hNi⟩ : ∃ i : ℕ, i ∈ Windows.admissible job.height ∧ N ≤ i := by
    cases heq : job.assignment with
    | none =>
        obtain ⟨i, hi⟩ := h.2.2.2.1
        refine ⟨Jobs.windowFirst job.height, Jobs.windowFirst_mem_of_eligible hi, ?_⟩
        simpa only [PendingAt, heq] using hpending.2
    | some indices =>
        have hall := h.2.2.2.2
        rw [heq] at hall
        have hpos : 0 < indices.card := by rw [hall.1]; exact h.2.2.1
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        refine ⟨i, hall.2 hi, ?_⟩
        have hp := hpending.2
        rw [heq] at hp
        exact hp i hi
  have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hNiReal : (N : ℝ) ≤ i := by exact_mod_cast hNi
  have hanti := (Windows.windowFunction_strictAntiOn (a := 11 / 10) (by norm_num)).antitoneOn
    hnpos hipos hNiReal
  exact hi.2.2.trans hanti

theorem assignment_first_exists {job : JobRecord} (h : job.Valid) {indices : Finset ℕ}
    (hassigned : job.assignment = some indices) :
    ∃ first : ℕ, first ∈ indices ∧ ∀ i ∈ indices, first ≤ i := by
  have hall := h.2.2.2.2
  rw [hassigned] at hall
  have hpos : 0 < indices.card := by rw [hall.1]; exact h.2.2.1
  have hne := Finset.card_pos.mp hpos
  exact ⟨indices.min' hne, indices.min'_mem hne, fun i hi => indices.min'_le i hi⟩

theorem pending_at_first {job : JobRecord} {indices : Finset ℕ} {first : ℕ}
    (hnotstarted : job.started = false) (hassigned : job.assignment = some indices)
    (hfirst : ∀ i ∈ indices, first ≤ i) : job.PendingAt first := by
  refine ⟨hnotstarted, ?_⟩
  rw [hassigned]
  exact hfirst

end JobRecord

structure Registry where
  registered : Finset PieceId
  records : PieceId → JobRecord

namespace Registry

/-- The load sums over all registered records, including activated parents. -/
def principalLoad (registry : Registry) (N : ℕ) : ℝ :=
  ∑ key ∈ registry.registered, match key with
  | .principal _ => Jobs.fractionalLoad N (registry.records key).width (registry.records key).height
  | _ => 0

def endpointLoad (registry : Registry) (N : ℕ) : ℝ :=
  ∑ key ∈ registry.registered, match key with
  | .endpoint _ => Jobs.fractionalLoad N (registry.records key).width (registry.records key).height
  | _ => 0

def activate (registry : Registry) (key : PieceId) : Registry :=
  { registry with records := Function.update registry.records key (registry.records key).activate }

theorem activation_preserves_loads (registry : Registry) (key : PieceId) (N : ℕ) :
    (registry.activate key).principalLoad N = registry.principalLoad N ∧
      (registry.activate key).endpointLoad N = registry.endpointLoad N := by
  constructor <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    by_cases hik : i = key
  all_goals
    cases i <;> simp [activate, hik, JobRecord.activate]

/-- Correspondence with the currently waiting geometric parents. The record
is retained after a parent disappears from the geometric partition. -/
def MatchesWaiting (registry : Registry) (state : State) (N : ℕ) : Prop :=
  ∀ key ∈ state.active, key.IsJob →
    key ∈ registry.registered ∧ (registry.records key).Valid ∧
      (registry.records key).PendingAt N ∧
      (registry.records key).height = (state.rectangles key).shortSide

theorem waiting_short_sides {registry : Registry} {state : State} {N : ℕ}
    (hN : 1 ≤ N) (hmatch : registry.MatchesWaiting state N) :
    ∀ key ∈ state.active, key.IsJob →
      (state.rectangles key).shortSide ≤ Windows.windowFunction (11 / 10) N := by
  intro key hkey hjob
  obtain ⟨_, hvalid, hpending, hheight⟩ := hmatch key hkey hjob
  rw [← hheight]
  exact JobRecord.waiting_height_bound hvalid hN hpending

theorem matches_waiting_geometry {registry : Registry} {state : State} {N : ℕ}
    (hN : 1 ≤ N) (hgeometry : state.JobGeometry) (hmatch : registry.MatchesWaiting state N)
    (hbudget : (PrimaryAreaBounds.endpointIds state).sum (fun i =>
      (state.rectangles (.endpoint i)).width + (state.rectangles (.endpoint i)).height) ≤
        Reservoir.endpointBudget)
    (hspan : ∀ i : ℕ, PieceId.tile i ∈ state.active → N ≤ i →
      (i : ℝ) ≤ N + 3 * (N : ℝ) ^ (3 / 4 : ℝ)) :
    PrimaryAreaBounds.WaitingGeometry state N
      (fun i => (state.rectangles (.principal i)).shortSide) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hbudget, hspan⟩
  · intro i hi
    exact hgeometry.principal_source_positive ((PrimaryAreaBounds.mem_principalSources state i).mp hi)
  · intro i hi
    exact hgeometry.principal_gap_profile ((PrimaryAreaBounds.mem_principalSources state i).mp hi)
  · intro i hi
    exact hgeometry.principal_area_formula ((PrimaryAreaBounds.mem_principalSources state i).mp hi)
  · intro i hi
    exact waiting_short_sides hN hmatch (.principal i)
      ((PrimaryAreaBounds.mem_principalSources state i).mp hi) trivial
  · intro i hi
    exact waiting_short_sides hN hmatch (.endpoint i)
      ((PrimaryAreaBounds.mem_endpointIds state i).mp hi) trivial

end Registry

inductive IndexLabel where
  | unrevealed
  | main
  | inherited (job : PieceId)
  deriving DecidableEq

namespace Registry

def RespectsLabels (registry : Registry) (label : ℕ → IndexLabel) : Prop :=
  ∀ key ∈ registry.registered, ∀ indices : Finset ℕ,
    (registry.records key).assignment = some indices → ∀ i ∈ indices, label i = .inherited key

/-- Every geometrically materialized tile belongs either to a previously
started main row or to an already activated inherited row. -/
def MaterializedSources (registry : Registry) (state : State) (mainReserved : Finset ℕ) : Prop :=
  ∀ i : ℕ, PieceId.tile i ∈ state.active → i ∈ mainReserved ∨
    ∃ key ∈ registry.registered, (registry.records key).started = true ∧
      ∃ indices : Finset ℕ, (registry.records key).assignment = some indices ∧ i ∈ indices

theorem assignments_disjoint {registry : Registry} {label : ℕ → IndexLabel}
    (hlabels : registry.RespectsLabels label) {key other : PieceId}
    (hkey : key ∈ registry.registered) (hother : other ∈ registry.registered) (hne : key ≠ other)
    {indices others : Finset ℕ}
    (hindices : (registry.records key).assignment = some indices)
    (hothers : (registry.records other).assignment = some others) : Disjoint indices others := by
  apply Finset.disjoint_left.mpr
  intro i hi ho
  have heq := (hlabels key hkey indices hindices i hi).symm.trans
    (hlabels other hother others hothers i ho)
  exact hne (IndexLabel.inherited.inj heq)

/-- Delaying activation to the first assigned member guarantees that a new
inherited row's tiles have not already been materialized by another row. -/
theorem unstarted_assignment_tiles_fresh {registry : Registry} {state : State}
    {label : ℕ → IndexLabel} {mainReserved : Finset ℕ}
    (hlabels : registry.RespectsLabels label)
    (hmaterialized : registry.MaterializedSources state mainReserved)
    (hmain : ∀ i ∈ mainReserved, label i = .main)
    {key : PieceId} (hkey : key ∈ registry.registered)
    (hnotstarted : (registry.records key).started = false) {indices : Finset ℕ}
    (hassigned : (registry.records key).assignment = some indices) :
    ∀ i ∈ indices, PieceId.tile i ∉ state.active := by
  intro i hi hactive
  have howner := hlabels key hkey indices hassigned i hi
  rcases hmaterialized i hactive with hm | ⟨other, hother, hstarted, others, hassignedOther, ho⟩
  · have heq := howner.symm.trans (hmain i hm)
    cases heq
  · have heq := howner.symm.trans (hlabels other hother others hassignedOther i ho)
    have hsame := IndexLabel.inherited.inj heq
    subst other
    rw [hnotstarted] at hstarted
    contradiction

/-- A later main row does not reuse old main members or inherited labels. -/
theorem future_main_tiles_fresh {registry : Registry} {state : State}
    {label : ℕ → IndexLabel} {mainReserved : Finset ℕ} {S : ℕ}
    (hlabels : registry.RespectsLabels label)
    (hmaterialized : registry.MaterializedSources state mainReserved)
    (hbefore : ∀ i ∈ mainReserved, i < S) {i : ℕ} (hi : S ≤ i) (hmain : label i = .main) :
    PieceId.tile i ∉ state.active := by
  intro hactive
  rcases hmaterialized i hactive with hm | ⟨key, hkey, _, indices, hassigned, himem⟩
  · have hlt := hbefore i hm
    omega
  · have heq := hmain.symm.trans (hlabels key hkey indices hassigned i himem)
    cases heq

theorem initial_materializedSources (m : ℕ) (side : ℝ) (hs : 0 ≤ side) :
    (⟨∅, fun _ => ⟨0, 0, m, none, false⟩⟩ : Registry).MaterializedSources (State.initial side hs) ∅ := by
  intro i hi
  simp [State.initial] at hi

def MaterializedComplete (registry : Registry) (state : State) (mainReserved : Finset ℕ) : Prop :=
  (∀ i ∈ mainReserved, PieceId.tile i ∈ state.active) ∧
    ∀ key ∈ registry.registered, (registry.records key).started = true →
      ∀ indices : Finset ℕ, (registry.records key).assignment = some indices →
        ∀ i ∈ indices, PieceId.tile i ∈ state.active

/-- At an assigned index, the row is either already materialized, or the
current index is precisely its first member. This justifies the activation
branch of the physical protocol. -/
theorem inherited_action_at_cursor {registry : Registry} {state : State}
    {mainReserved : Finset ℕ} {N : ℕ}
    (hcomplete : registry.MaterializedComplete state mainReserved)
    {key : PieceId} (hkey : key ∈ registry.registered) {indices : Finset ℕ}
    (hassigned : (registry.records key).assignment = some indices) (hN : N ∈ indices)
    (hwaiting : (registry.records key).started = false → (registry.records key).PendingAt N) :
    PieceId.tile N ∈ state.active ∨
      ((registry.records key).started = false ∧ ∀ i ∈ indices, N ≤ i) := by
  cases hstarted : (registry.records key).started with
  | false =>
      apply Or.inr
      refine ⟨rfl, ?_⟩
      have hp := (hwaiting hstarted).2
      rw [hassigned] at hp
      exact hp
  | true => exact Or.inl (hcomplete.2 key hkey hstarted indices hassigned N hN)

/-- Every earlier main label has been included in a preceding main batch;
the newly requested main row starts exactly at `nextMain`. -/
theorem main_action_at_cursor {registry : Registry} {state : State}
    {mainReserved : Finset ℕ} {label : ℕ → IndexLabel} {N nextMain : ℕ}
    (hcomplete : registry.MaterializedComplete state mainReserved)
    (hN : N ≤ nextMain) (hlabel : label N = .main)
    (hcovered : ∀ i : ℕ, N ≤ i → i < nextMain → label i = .main → i ∈ mainReserved) :
    PieceId.tile N ∈ state.active ∨ N = nextMain := by
  rcases hN.lt_or_eq with hlt | heq
  · exact Or.inl (hcomplete.1 N (hcovered N le_rfl hlt hlabel))
  · exact Or.inr heq

theorem no_two_jobs_first_at_same_index {registry : Registry} {label : ℕ → IndexLabel}
    (hlabels : registry.RespectsLabels label) {key other : PieceId}
    (hkey : key ∈ registry.registered) (hother : other ∈ registry.registered)
    {indices others : Finset ℕ} {N : ℕ}
    (hassigned : (registry.records key).assignment = some indices)
    (hassignedOther : (registry.records other).assignment = some others)
    (hN : N ∈ indices) (hNother : N ∈ others) : key = other := by
  have heq := (hlabels key hkey indices hassigned N hN).symm.trans
    (hlabels other hother others hassignedOther N hNother)
  exact IndexLabel.inherited.inj heq

end Registry

/-- Creation and immediate activation cannot coincide. Applied to both
children of every actual cut, this excludes an infinite same-time cascade. -/
theorem created_job_acts_strictly_later {creation index : ℕ} (hcreation : 1 ≤ creation)
    (hearly : (creation : ℝ) ≤ (3 / 4 : ℝ) * index) : creation < index := by
  have hcpos : (0 : ℝ) < creation := by exact_mod_cast (show 0 < creation by omega)
  have hlt : (creation : ℝ) < index := by nlinarith
  exact_mod_cast hlt

theorem activated_rows_count_bound {Row : Type*} (rows : Finset Row)
    (firstIndex : Row → ℕ) {m L : ℕ}
    (hindices : ∀ r ∈ rows, m ≤ firstIndex r ∧ firstIndex r ≤ L)
    (hunique : Set.InjOn firstIndex (↑rows)) : rows.card ≤ L + 1 - m := by
  classical
  have hsubset : rows.image firstIndex ⊆ Finset.Icc m L := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr (hindices r hr)
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injOn hunique, Nat.card_Icc] at hcard
  exact hcard

end

end TailPacking.Scheduling
