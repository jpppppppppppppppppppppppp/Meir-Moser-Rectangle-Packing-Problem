import ProofFormalization.RuntimeGeometry

/-! Actual row-selection commands produce the runtime's geometric row witness. -/

namespace TailPacking.RuntimeGeometry

open PackingState Scheduling MainRows MainSelectionMeasurability

noncomputable section

theorem heightMark_bounds {first : ℕ} (hscale : HeightScale (first : ℝ)) (mark : ℝ) :
    1 + heightMargin (first : ℝ) ≤ ConstructionRuntime.heightMark first mark ∧
      ConstructionRuntime.heightMark first mark ≤ 11 / 10 - heightMargin (first : ℝ) := by
  have hunit := ConstructionRuntime.unitMark_mem mark
  have hlength : 0 ≤ 1 / 10 - 2 * heightMargin (first : ℝ) := by linarith [hscale.margin]
  have hlo := mul_nonneg hlength hunit.1
  have hhi := mul_le_mul_of_nonneg_left hunit.2.le hlength
  unfold ConstructionRuntime.heightMark
  constructor <;> linarith

/-- The greedy batch contains at least two tiles. The first has index S,
and the second has index at most 2S, so its width already exceeds 3/(2S),
which bounds every permitted row height. Thus a main strip fits automatically. -/
theorem batch_height_le_width {main : Set ℕ} {m S : ℕ} {a W U : ℝ}
    (batch : MainRowBatch main m S a W)
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ)) : markedHeight (S : ℝ) U ≤ W := by
  have hS : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) batch.scale.large
  have hcountReal : (2 : ℝ) ≤ batch.selection.count := by
    linarith [batch.count_lower, batch.scale.lowerWidth]
  have hcount : 2 ≤ batch.selection.count := by exact_mod_cast hcountReal
  have hsecond : batch.indices 1 ∈ batch.members :=
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
  have hsecondBounds := batch.member_bounds hsecond
  have hi : (0 : ℝ) < batch.indices 1 := hS.trans_le (by exact_mod_cast hsecondBounds.1)
  have hw := one_div_le_one_div_of_le hi hsecondBounds.2.2.2
  have hprefix := RowPacking.prefix_monotone
    (reciprocalWidths (mainCandidates main S (Bins.binStart m (batch.bin + 2))))
    (fun j => div_nonneg (by norm_num) (Nat.cast_nonneg _)) hcount
  have hfirst : batch.indices 0 = S := batch.first_index
  have htwo : RowPacking.rowOffset
      (reciprocalWidths (mainCandidates main S (Bins.binStart m (batch.bin + 2)))) 2 =
      1 / (S : ℝ) + 1 / (batch.indices 1 : ℝ) := by
    rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, RowPacking.prefix_succ, RowPacking.prefix_succ,
      RowPacking.prefix_zero, zero_add]
    change 1 / (batch.indices 0 : ℝ) + 1 / (batch.indices 1 : ℝ) = _
    rw [hfirst]
  rw [htwo] at hprefix
  have hfitting := batch.selection.fits
  have hreserve := mainReserve_pos hS
  have harith : 1 / (S : ℝ) + 1 / (2 * (S : ℝ)) = (3 / 2 : ℝ) / (S : ℝ) := by
    field_simp
    ring
  have hheight := (marked_height_bounds batch.height_scale hUlower hUupper).2
  linarith

/-- At the uniform stronger scale the main strip uses at most half the
primary width, as required by the aspect-ratio argument. -/
theorem batch_height_le_half_width {main : Set ℕ} {m S : ℕ} {a W U : ℝ}
    (batch : MainRowBatch main m S a W) (hlarge : 12 ≤ a * Real.sqrt (S : ℝ))
    (hUlower : 1 + heightMargin (S : ℝ) ≤ U)
    (hUupper : U ≤ 11 / 10 - heightMargin (S : ℝ)) : markedHeight (S : ℝ) U ≤ W / 2 := by
  have hS : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) batch.scale.large
  have hcount : (6 : ℝ) ≤ batch.selection.count := by linarith [batch.count_lower]
  have hsum : (batch.selection.count : ℝ) * (1 / (2 * (S : ℝ))) ≤
      RowPacking.rowOffset (reciprocalWidths (mainCandidates main S (Bins.binStart m (batch.bin + 2))))
        batch.selection.count := by
    calc
      (batch.selection.count : ℝ) * (1 / (2 * (S : ℝ))) =
          ∑ j ∈ Finset.range batch.selection.count, (1 / (2 * (S : ℝ))) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hjmem : batch.indices j ∈ batch.members := Finset.mem_image.mpr ⟨j, hj, rfl⟩
        have hi := batch.member_bounds hjmem
        exact one_div_le_one_div_of_le (hS.trans_le (by exact_mod_cast hi.1)) hi.2.2.2
  have hscaled := mul_le_mul_of_nonneg_right hcount (show 0 ≤ 1 / (2 * (S : ℝ)) by positivity)
  have harith : (6 : ℝ) * (1 / (2 * (S : ℝ))) = 2 * ((3 / 2 : ℝ) / (S : ℝ)) := by
    field_simp
    ring
  have hfit := batch.selection.fits
  have hreserve := mainReserve_pos hS
  have hheight := (marked_height_bounds batch.height_scale hUlower hUupper).2
  linarith

/-- No strengthened scale is left as a main-batch hypothesis: for fixed
a > 0 it holds uniformly beyond one index, for every actual greedy batch. -/
theorem eventually_batch_half_width (a : ℝ) (ha : 0 < a) :
    ∀ᶠ S : ℕ in Filter.atTop, ∀ (main : Set ℕ) (m : ℕ) (W U : ℝ)
      (_batch : MainRowBatch main m S a W),
      1 + heightMargin (S : ℝ) ≤ U → U ≤ 11 / 10 - heightMargin (S : ℝ) →
      markedHeight (S : ℝ) U ≤ W / 2 := by
  filter_upwards [eventually_mainScale (a / 3) (by linarith)] with S hscale
  intro main m W U batch hlower hupper
  apply batch_height_le_half_width batch _ hlower hupper
  linarith [hscale.lowerWidth]

/-- The actual height command checks the already selected finite set and
produces a row agreeing with the genuine greedy row on every used index. -/
theorem Certificate.finishHeight_ready {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hparent : runtime.parent = none) (hprimary : PieceId.primary ∈ runtime.physical.geometry.active)
    (batch : MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide)
    (hselected : runtime.selected = batch.members)
    (hnext : runtime.selectedNext = batch.indices batch.selection.count)
    (hbefore : ∀ i ∈ runtime.physical.mainReserved, i < runtime.physical.cursor)
    (mark : ℝ) :
    ∃ row, (ConstructionRuntime.finishHeight runtime mark).row = some row ∧
      (ConstructionRuntime.finishHeight runtime mark).phase = .prepareSplit ∧
      Nonempty (Certificate m a (ConstructionRuntime.finishHeight runtime mark)) ∧
      RowReady m a (ConstructionRuntime.finishHeight runtime mark) row := by
  have hU := heightMark_bounds batch.height_scale mark
  have hfit := (batch_height_le_width batch hU.1 hU.2).trans
    (show (runtime.physical.geometry.rectangles .primary).shortSide ≤
      (runtime.physical.geometry.rectangles .primary).longSide from min_le_max)
  obtain ⟨row, hchecked, hw, hh, hd, hi, he⟩ := mainCheckedRow_agrees_with_batch hm batch hU.1 hU.2
  have hmembers := mainSelectedMembers_eq_batch hm batch
  have hc : CheckedRows.checkRow (runtime.physical.geometry.rectangles .primary).shortSide
      (markedHeight (runtime.physical.cursor : ℝ) (ConstructionRuntime.heightMark runtime.physical.cursor mark))
      runtime.selected = some row := by
    simpa only [mainCheckedRow, hmembers, hselected] using hchecked
  have hruntime : ConstructionRuntime.finishHeight runtime mark =
      { runtime with phase := .prepareSplit, row := some row } := by
    simp only [ConstructionRuntime.finishHeight, hc]
  rw [hruntime]
  refine ⟨row, rfl, rfl, ⟨certificate.transport rfl rfl rfl⟩, ?_⟩
  exact .main hparent hprimary batch _ hU.1 hU.2 hfit hbefore ⟨hw, hh, hd, hi⟩ hnext

/-- The main command fixes the finite prefix and next index before the
fresh height mark. Its count and membership equal the certified greedy choice. -/
theorem Certificate.chooseMain_selection {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (batch : MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide)
    (hbins : ConstructionRuntime.requiredBinFailure runtime {batch.bin, batch.bin + 1} = none) :
    ConstructionRuntime.chooseMain m runtime =
      { runtime with
        phase := .height
        selected := batch.members
        selectedNext := batch.indices batch.selection.count
        parent := none
        row := none } ∧
      Nonempty (Certificate m a (ConstructionRuntime.chooseMain m runtime)) := by
  have hbin := containingBin_unique hm batch.bin_start batch.bin_end
  have hmargin : heightMargin (runtime.physical.cursor : ℝ) ≤ 1 / 20 := by
    linarith [batch.height_scale.margin]
  have hcount := checkedCount_eq_selection batch.selection
  have hmembers := mainSelectedMembers_eq_batch hm batch
  have hruntime : ConstructionRuntime.chooseMain m runtime =
      { runtime with
        phase := .height
        selected := batch.members
        selectedNext := batch.indices batch.selection.count
        parent := none
        row := none } := by
    simp only [ConstructionRuntime.chooseMain, hbin, hbins, if_pos hmargin, hcount, hmembers]
    rfl
  exact ⟨hruntime, hruntime ▸ ⟨certificate.transport rfl rfl rfl⟩⟩


/-- The two real main-row commands compose: selection is fixed first,
then every real height mark produces a checked row ready for physical execution. -/
theorem Certificate.chooseMain_finishHeight_ready {m : ℕ} {a : ℝ} {runtime : ConstructionRuntime.State}
    (certificate : Certificate m a runtime) (hm : 1 ≤ m)
    (hprimary : PieceId.primary ∈ runtime.physical.geometry.active)
    (batch : MainRowBatch {i | runtime.physical.labels i = .main} m runtime.physical.cursor a
      (runtime.physical.geometry.rectangles .primary).shortSide)
    (hbins : ConstructionRuntime.requiredBinFailure runtime {batch.bin, batch.bin + 1} = none)
    (hbefore : ∀ i ∈ runtime.physical.mainReserved, i < runtime.physical.cursor) (mark : ℝ) :
    let after := ConstructionRuntime.finishHeight (ConstructionRuntime.chooseMain m runtime) mark
    ∃ row, after.row = some row ∧ after.phase = .prepareSplit ∧
      Nonempty (Certificate m a after) ∧ RowReady m a after row := by
  have hselection := certificate.chooseMain_selection hm batch hbins
  dsimp only
  rw [hselection.1]
  let selected : ConstructionRuntime.State :=
    { runtime with
      phase := .height
      selected := batch.members
      selectedNext := batch.indices batch.selection.count
      parent := none
      row := none }
  have selectedCertificate : Certificate m a selected := certificate.transport rfl rfl rfl
  exact selectedCertificate.finishHeight_ready hm rfl hprimary batch rfl rfl hbefore mark

end

end TailPacking.RuntimeGeometry
