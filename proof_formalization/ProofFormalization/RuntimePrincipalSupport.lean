import ProofFormalization.RuntimePrincipalCorollary
import ProofFormalization.RuntimeSourceRows
import ProofFormalization.PhysicalFreeze

/-! Positive principal reservations require an actual source tile in the narrow
source band. The real bounded-span invariant then forces the program to have
reached the physical source freeze, without conditioning on future success. -/
namespace TailPacking.PrincipalLedger

open Set PackingState Scheduling
noncomputable section
set_option maxHeartbeats 800000

/-- Every historic row member keeps its actual tile and its original admissibility. -/
theorem Trace.entries_members {m : ℕ} {state : Physical.State} {entries : List Entry}
    (trace : Trace m state entries) :
    ∀ entry ∈ entries, ∀ i ∈ entry.members,
      16 ≤ i ∧ i ∈ Windows.admissible entry.height ∧ PieceId.tile i ∈ state.geometry.active := by
  induction trace with
  | initial => simp
  | @bookkeeping before entries previous after hgeometry hregistered hpersist ih =>
      intro entry he i hi
      have h := ih entry he i hi
      exact ⟨h.1, h.2.1, hgeometry ▸ h.2.2⟩
  | @main before entries previous core row hfit hunused hindices heligible theta ht₀ ht₁ nextMain ih =>
      intro entry he i hi
      rcases List.mem_cons.mp he with rfl | hold
      · change i ∈ rowMembers row at hi
        obtain ⟨j, hj⟩ := (mem_rowMembers row i).mp hi
        refine ⟨hj ▸ hindices j j.isLt, hj ▸ heligible j j.isLt, ?_⟩
        exact (Physical.State.mainGeometry_tile_mem_iff before row hfit theta ht₀ ht₁ i).mpr (Or.inr hi)
      · have h := ih entry hold i hi
        exact ⟨h.1, h.2.1,
          (Physical.State.mainGeometry_tile_mem_iff before row hfit theta ht₀ ht₁ i).mpr (Or.inl h.2.2)⟩
  | @inherited before entries previous core parent hparent row hunused hindices heligible theta ht₀ ht₁ ih =>
      intro entry he i hi
      rcases List.mem_cons.mp he with rfl | hold
      · change i ∈ rowMembers row at hi
        obtain ⟨j, hj⟩ := (mem_rowMembers row i).mp hi
        refine ⟨hj ▸ hindices j j.isLt, hj ▸ heligible j j.isLt, ?_⟩
        exact (Physical.State.inheritedGeometry_tile_mem_iff before parent hparent row theta ht₀ ht₁ i).mpr (Or.inr hi)
      · have h := ih entry hold i hi
        exact ⟨h.1, h.2.1,
          (Physical.State.inheritedGeometry_tile_mem_iff before parent hparent row theta ht₀ ht₁ i).mpr (Or.inl h.2.2)⟩

theorem positive_entriesLoad_entry (entries : List Entry) (N : ℕ)
    (hpositive : 0 < entriesLoad entries N) : ∃ entry ∈ entries, 0 < entry.load N := by
  induction entries with
  | nil => simp [entriesLoad] at hpositive
  | cons entry entries ih =>
      by_cases hhead : 0 < entry.load N
      · exact ⟨entry, List.mem_cons_self, hhead⟩
      · have htail : 0 < entriesLoad entries N := by
          simp only [entriesLoad, List.map_cons, List.sum_cons] at hpositive ⊢
          linarith
        obtain ⟨old, hold, hp⟩ := ih htail
        exact ⟨old, List.mem_cons_of_mem _ hold, hp⟩

/-- A positive actual principal load has a materialized source in the sharp band. -/
theorem Trace.positive_load_source {m : ℕ} {state : Physical.State} {entries : List Entry}
    (trace : Trace m state entries) (N : ℕ) (hpositive : 0 < state.registry.principalLoad N) :
    ∃ i : ℕ, PieceId.tile i ∈ state.geometry.active ∧
      (N : ℝ) ^ (4 / 5 : ℝ) - 2 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (i : ℝ) ∧
      (i : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by
  rw [trace.principalLoad_eq N] at hpositive
  obtain ⟨entry, he, hp⟩ := positive_entriesLoad_entry entries N hpositive
  have hex : ∃ i ∈ entry.members,
      0 < Jobs.fractionalLoad N (1 / (i : ℝ)) (entry.height - 1 / ((i : ℝ) + 1)) := by
    by_contra hn
    push_neg at hn
    have hz : entry.load N ≤ 0 := Finset.sum_nonpos hn
    linarith
  obtain ⟨i, hi, hip⟩ := hex
  have hmem := trace.entries_members entry he i hi
  have hN := Sources.positive_fractionalLoad_eligible N _ _ hip
  have hprof := (Windows.admissible_iff_profile entry.height i).mp hmem.2.1
  exact ⟨i, hmem.2.2, Sources.source_support_narrow i N hmem.2.1.1 _ hN hprof.2⟩

/-- The narrow source band and the actual sublinear materialization span force
a strictly larger physical cursor than the source freezing time. -/
theorem Trace.positive_load_after_freeze {m : ℕ} {state : Physical.State} {entries : List Entry}
    (trace : Trace m state entries) (hspan : state.BoundedSpan) (N : ℕ)
    (hS : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hpositive : 0 < state.registry.principalLoad N) :
    (85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) < state.cursor := by
  obtain ⟨i, hi, hlo, _⟩ := trace.positive_load_source N hpositive
  have hmat := hspan i hi
  let S := (N : ℝ) ^ (4 / 5 : ℝ)
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hroot : (40 : ℝ) ≤ S ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 40 ^ 4) hS (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa only [Windows.fourth_root_fourth_power (by norm_num : (0 : ℝ) ≤ 40)] using h
  have hproduct : S ^ (1 / 4 : ℝ) * S ^ (3 / 4 : ℝ) = S := by
    rw [← Real.rpow_add hS0]
    norm_num
  have herror : 40 * S ^ (3 / 4 : ℝ) ≤ S := by
    have h := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hS0.le (3 / 4 : ℝ))
    rwa [hproduct] at h
  by_contra hcursor
  have hc : (state.cursor : ℝ) ≤ (85 / 100 : ℝ) * S := le_of_not_gt hcursor
  have hcS : (state.cursor : ℝ) ≤ S := by linarith
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg state.cursor) hcS (by norm_num : (0 : ℝ) ≤ 3 / 4)
  change S - 2 * S ^ (3 / 4 : ℝ) ≤ (i : ℝ) at hlo
  have hpow0 := Real.rpow_pos_of_pos hS0 (3 / 4 : ℝ)
  linarith

/-- Uniform actual-run form: positive principal load can never occur before
the physical freeze, including executions that later terminate with a failure. -/
theorem eventually_positive_load_after_freeze (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ (horizon time : ℕ) (sample : AdaptiveQueries.Sample) (N : ℕ),
      (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      0 < (ConstructionRuntime.run m horizon time sample).physical.registry.principalLoad N →
      (85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) <
        (ConstructionRuntime.run m horizon time sample).physical.cursor := by
  obtain ⟨b, hb, htrace⟩ := eventually_run_principalLoad_decomposition a ha haUpper
  obtain ⟨c, hc, hinvariant⟩ := RuntimeGeometry.eventually_run_invariant a ha haUpper
  refine ⟨max b c, hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon time sample N hS hp
  obtain ⟨entries, trace, _, _⟩ := htrace m ((le_max_left b c).trans hm) horizon time sample
  obtain ⟨invariant⟩ := hinvariant m ((le_max_right b c).trans hm) horizon time sample
  exact trace.positive_load_after_freeze invariant.frame.span N hS hp

/-- Initial-boundary correction: if the nominal freeze is before m, freeze at
the empty initial history rather than requiring the cursor to move backwards. -/
def physicalFreezeIndex (m N : ℕ) : ℕ := max m ⌊(85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)⌋₊

def historyCursor (m horizon : ℕ) (time : ℕ) (h : AdaptiveQueries.History time) : ℕ :=
  (QueryMachine.foldState (ConstructionRuntime.initial m) ConstructionRuntime.command
    (ConstructionRuntime.step m horizon) time h).physical.cursor

def runtimePolicy (m horizon : ℕ) : AdaptiveQueries.Policy :=
  QueryMachine.policy (QueryMachine.stateDecision (ConstructionRuntime.initial m)
    ConstructionRuntime.command (ConstructionRuntime.step m horizon))

theorem historyCursor_actual (m horizon time : ℕ) (sample : AdaptiveQueries.Sample) :
    historyCursor m horizon time (AdaptiveQueries.history (runtimePolicy m horizon) time sample) =
      (ConstructionRuntime.run m horizon time sample).physical.cursor := rfl

/-- Every positive-load trajectory has an actual, unique first-hitting history
at max(m, nominal freeze). No success condition and no deterministic query-count bound are used. -/
theorem eventually_positive_load_has_freeze (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ (horizon time : ℕ) (sample : AdaptiveQueries.Sample) (N : ℕ),
      (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      0 < (ConstructionRuntime.run m horizon time sample).physical.registry.principalLoad N →
      ∃ first ≤ time,
        SourceFreeze.FirstReached (historyCursor m horizon) (physicalFreezeIndex m N) first
          (AdaptiveQueries.history (runtimePolicy m horizon) first sample) ∧
        (ConstructionRuntime.run m horizon first sample).physical.cursor = physicalFreezeIndex m N := by
  obtain ⟨m₀, hm₀, hcursor⟩ := eventually_positive_load_after_freeze a ha haUpper
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time sample N hS hp
  have hc := hcursor m hm horizon time sample N hS hp
  have hfloor : ⌊(85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)⌋₊ ≤
      (ConstructionRuntime.run m horizon time sample).physical.cursor := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (85 / 100 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) by positivity)
    exact_mod_cast h.trans hc.le
  have hreach : physicalFreezeIndex m N ≤ (ConstructionRuntime.run m horizon time sample).physical.cursor :=
    max_le (ConstructionRuntime.run_cursor_bounds m horizon time sample).1 hfloor
  obtain ⟨first, hfirst, hf⟩ := SourceFreeze.exists_firstReached_of_reaches
    (runtimePolicy m horizon) (historyCursor m horizon) (physicalFreezeIndex m N) time sample hreach
  refine ⟨first, hfirst, hf, ?_⟩
  exact SourceFreeze.FirstReached.cursor_eq hf (le_max_left _ _)
    (fun j => (ConstructionRuntime.run_cursor_step m horizon j sample).2)

end
end TailPacking.PrincipalLedger
