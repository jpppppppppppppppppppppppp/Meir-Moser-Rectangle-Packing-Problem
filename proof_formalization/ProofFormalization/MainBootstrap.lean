import ProofFormalization.GeometricFrame
import ProofFormalization.RuntimeLabels

/-!
# Recovering the main-row width from the actual geometric partition

The provisional width hypothesis is proved from the initialized geometric and
budget invariants. It is not an additional hypothesis about a successful run.
The local statements here are used in the subsequent runtime induction.
-/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling Filter

noncomputable section

theorem inverse_sqrt_eq_negative_half_power (N : ℕ) :
    1 / Real.sqrt (N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg N)]
  simp only [one_div]

/-- The area estimate applies to the actual waiting pieces and actual future
tiles of the runtime, with the endpoint bound supplied by its budget trace. -/
theorem eventually_certificate_primary_area (a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → ∀ runtime,
      Certificate m a runtime → GeometricFrame m runtime.physical →
      (1 / 10 : ℝ) / runtime.physical.cursor ≤
          (runtime.physical.geometry.rectangles .primary).area ∧
        (runtime.physical.geometry.rectangles .primary).area ≤
          1 / (runtime.physical.cursor : ℝ) := by
  obtain ⟨N₀, hN₀, harea⟩ := PrimaryAreaBounds.eventually_primary_area_one_tenth
  obtain ⟨M₀, hM₀, hendpoint⟩ := PhysicalBudgets.Trace.eventually_endpoint_budget a ha
  refine ⟨max N₀ M₀, hN₀.trans (le_max_left _ _), ?_⟩
  intro m hm runtime certificate frame
  have hmN : N₀ ≤ m := (le_max_left _ _).trans hm
  have hmM : M₀ ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := hN₀.trans hmN
  have hcursor : 1 ≤ runtime.physical.cursor := hm1.trans certificate.core.cursor_lower
  have hbudget := hendpoint m hmM runtime.physical certificate.data certificate.trace
  have hbudget' : (PrimaryAreaBounds.endpointIds runtime.physical.geometry).sum (fun i =>
      (runtime.physical.geometry.rectangles (.endpoint i)).width +
        (runtime.physical.geometry.rectangles (.endpoint i)).height) ≤ Reservoir.endpointBudget := by
    have hpositive : 0 < Reservoir.endpointBudget := by norm_num [Reservoir.endpointBudget]
    linarith
  have hwaiting := Registry.matches_waiting_geometry hcursor certificate.core.job_geometry
    (Registry.waitingCorrespondence_matchesWaiting certificate.core.waiting
      certificate.core.valid_records certificate.core.pending) hbudget'
    (fun i hi _ => frame.span i hi)
  have h := harea runtime.physical.cursor (hmN.trans certificate.core.cursor_lower) m hm1
    certificate.core.cursor_lower runtime.physical.geometry certificate.core.partition
    certificate.core.placed_prefix certificate.core.no_earlier _ hwaiting
  rwa [PrimaryAreaBounds.primary_area_eq_rectangle _ _ frame.primary_active] at h

/-- A strict improvement of the provisional constant: the shorter side is at
least one fifth of the inverse square root of the physical cursor. -/
theorem eventually_certificate_primary_width (a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → ∀ runtime,
      Certificate m a runtime → GeometricFrame m runtime.physical →
      (1 / 5 : ℝ) / Real.sqrt (runtime.physical.cursor : ℝ) ≤
          (runtime.physical.geometry.rectangles .primary).shortSide ∧
        (runtime.physical.geometry.rectangles .primary).shortSide ≤
          1 / Real.sqrt (runtime.physical.cursor : ℝ) := by
  obtain ⟨m₀, hm₀, harea⟩ := eventually_certificate_primary_area a ha
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm runtime certificate frame
  have h := harea m hm runtime certificate frame
  have hwidth := PrimaryAreaBounds.primary_width_improvement
    (runtime.physical.geometry.rectangles .primary)
    ((hm₀.trans hm).trans certificate.core.cursor_lower) frame.balanced.2 h.1 h.2
  rw [← inverse_sqrt_eq_negative_half_power] at hwidth
  simpa only [Rectangle.shortSide, mul_one_div] using hwidth

/-- Every legal main selection in a sufficiently late runtime has a genuine
greedy batch. All width and scale hypotheses are consequences of the preceding
invariants, and the threshold is uniform in the runtime and its labels. -/
theorem eventually_certificate_main_batch (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → ∀ runtime,
      Certificate m a runtime → GeometricFrame m runtime.physical →
      MainRows.DenseMainPositions {i | runtime.physical.labels i = .main} m →
      runtime.physical.labels runtime.physical.cursor = .main →
      Nonempty (MainRows.MainRowBatch {i | runtime.physical.labels i = .main}
        m runtime.physical.cursor a (runtime.physical.geometry.rectangles .primary).shortSide) := by
  obtain ⟨M₀, hM₀, hwidth⟩ := eventually_certificate_primary_width a ha
  obtain ⟨N₀, hscales⟩ := eventually_atTop.mp
    ((MainRows.eventually_mainScale a ha).and MainRows.eventually_heightScale)
  refine ⟨max M₀ N₀, hM₀.trans (le_max_left _ _), ?_⟩
  intro m hm runtime certificate frame hdense hmain
  have hmM : M₀ ≤ m := (le_max_left _ _).trans hm
  have hmN : N₀ ≤ m := (le_max_right _ _).trans hm
  have h := hwidth m hmM runtime certificate frame
  have hscale := hscales runtime.physical.cursor (hmN.trans certificate.core.cursor_lower)
  have hWlower : a / Real.sqrt (runtime.physical.cursor : ℝ) ≤
      (runtime.physical.geometry.rectangles .primary).shortSide :=
    (div_le_div_of_nonneg_right haUpper (Real.sqrt_nonneg _)).trans h.1
  exact ⟨MainRows.buildMainRowBatch (hM₀.trans hmM) certificate.core.cursor_lower hmain
    hdense hscale.1 hscale.2 hWlower h.2⟩

/-- The paper's provisional width constant is `1/10`. The actual runtime
already provides the density premise, without a probabilistic assumption. -/
theorem eventually_run_main_batch :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → ∀ horizon time sample,
      Certificate m (1 / 10) (ConstructionRuntime.run m horizon time sample) →
      GeometricFrame m (ConstructionRuntime.run m horizon time sample).physical →
      (ConstructionRuntime.run m horizon time sample).physical.labels
        (ConstructionRuntime.run m horizon time sample).physical.cursor = .main →
      Nonempty (MainRows.MainRowBatch
        {i | (ConstructionRuntime.run m horizon time sample).physical.labels i = .main}
        m (ConstructionRuntime.run m horizon time sample).physical.cursor (1 / 10)
        ((ConstructionRuntime.run m horizon time sample).physical.geometry.rectangles .primary).shortSide) := by
  obtain ⟨m₀, hm₀, hbatch⟩ := eventually_certificate_main_batch (1 / 10) (by norm_num) (by norm_num)
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm horizon time sample certificate frame hmain
  exact hbatch m hm _ certificate frame
    (ConstructionRuntime.run_denseMainPositions (hm₀.trans hm) horizon time sample) hmain

end

end TailPacking.RuntimeGeometry
