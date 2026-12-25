import ProofFormalization.RegistryNaturalWidths

/-! Uniform geometric scale and reserve bounds for all persistent records. -/

namespace TailPacking.Scheduling.JobRecord

noncomputable section

theorem early_height_bound {m : ℕ} (hm : AutomaticJobCreation.threshold ≤ m)
    {job : JobRecord} (hvalid : job.Valid) (hcreated : m ≤ job.created)
    (hearly : ∀ i ∈ Windows.admissible job.height, (job.created : ℝ) ≤ (3 / 4 : ℝ) * i) :
    (m : ℝ) * job.height ≤ (33 / 40 : ℝ) ∧ job.height ≤ 1 ∧ (m : ℝ) ≤ 1 / job.height := by
  obtain ⟨i, hi⟩ := hvalid.2.2.2.1
  have hbirth := hearly i hi
  have hmReal : (m : ℝ) ≤ job.created := by exact_mod_cast hcreated
  have hiReal : (m : ℝ) ≤ i := by linarith [Nat.cast_nonneg i (α := ℝ)]
  have hmi : m ≤ i := by exact_mod_cast hiReal
  have hbound := (AutomaticJobCreation.threshold_conditions (hm.trans hmi)).parent_window job.height hi.2.2
  have hproduct := mul_le_mul_of_nonneg_right (hmReal.trans hbirth) hvalid.1.le
  have hsmall : (m : ℝ) * job.height ≤ (33 / 40 : ℝ) := by nlinarith [hbound.1]
  exact ⟨hsmall, hbound.2, (le_div_iff₀ hvalid.1).mpr (hsmall.trans (by norm_num))⟩

theorem reserve_le_width_of_height_le_one {job : JobRecord} (hvalid : job.Valid) (hsmall : job.height ≤ 1) :
    Jobs.endpointReserve job.height ≤ job.width := by
  have hp := Real.rpow_le_self_of_le_one hvalid.1.le hsmall (show (1 : ℝ) ≤ 5 / 4 by norm_num)
  unfold Jobs.endpointReserve
  linarith [hvalid.1, hvalid.2.1]

end

end TailPacking.Scheduling.JobRecord

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

theorem run_registered_created_lower (m horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (key : PieceId) (hkey : key ∈ (run m horizon time sample).physical.registry.registered) :
    m ≤ ((run m horizon time sample).physical.registry.records key).created := by
  exact run_late_registered_created m horizon sample (Nat.zero_le time) key hkey
    (by simp [run_zero, initial, Physical.State.initial, Registry.empty])

theorem run_registered_scale {m : ℕ} (hm : AutomaticJobCreation.threshold ≤ m) (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample)
    (hvalid : (run m horizon time sample).physical.registry.AllValid)
    (hearly : (run m horizon time sample).physical.registry.CreationEarly)
    (key : PieceId) (hkey : key ∈ (run m horizon time sample).physical.registry.registered) :
    (m : ℝ) * ((run m horizon time sample).physical.registry.records key).height ≤ (33 / 40 : ℝ) ∧
      ((run m horizon time sample).physical.registry.records key).height ≤ 1 ∧
      (m : ℝ) ≤ 1 / ((run m horizon time sample).physical.registry.records key).height :=
  JobRecord.early_height_bound hm (hvalid key hkey)
    (run_registered_created_lower m horizon time sample key hkey) (hearly key hkey)

theorem run_registered_reserve_le_width {m : ℕ} (hm : AutomaticJobCreation.threshold ≤ m)
    (horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (hvalid : (run m horizon time sample).physical.registry.AllValid)
    (hearly : (run m horizon time sample).physical.registry.CreationEarly)
    (key : PieceId) (hkey : key ∈ (run m horizon time sample).physical.registry.registered) :
    Jobs.endpointReserve ((run m horizon time sample).physical.registry.records key).height ≤
      ((run m horizon time sample).physical.registry.records key).width :=
  JobRecord.reserve_le_width_of_height_le_one (hvalid key hkey)
    (run_registered_scale hm horizon time sample hvalid hearly key hkey).2.1

end

end TailPacking.ConstructionRuntime
