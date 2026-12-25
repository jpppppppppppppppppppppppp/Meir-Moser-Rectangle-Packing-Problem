import ProofFormalization.MainGroupLoads

namespace TailPacking.Endpoints

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def cutMark (v : ℝ) : ℝ := 1 / 3 + v / 15

theorem measurable_cutMark : Measurable cutMark := by unfold cutMark; fun_prop

theorem cutMark_preimage : cutMark ⁻¹' Ico (1 / 3 : ℝ) (2 / 5 : ℝ) = Ico (0 : ℝ) 1 := by
  ext v
  simp only [Set.mem_preimage, Set.mem_Ico, cutMark]
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

/-- The affine image of the actual uniform unit mark has exactly the paper's cut law. -/
theorem unitLaw_map_cutMark : MainGroups.unitLaw.map cutMark = splitLaw := by
  have hfun : cutMark = (fun x : ℝ => (1 / 3 : ℝ) + x) ∘ (fun v : ℝ => (1 / 15 : ℝ) * v) := by
    funext v
    simp only [cutMark, Function.comp_apply]
    ring
  have hmap : volume.map cutMark = (15 : ℝ≥0∞) • volume := by
    rw [hfun, ← Measure.map_map (measurable_const_add (1 / 3 : ℝ)) (measurable_const_mul (1 / 15 : ℝ)),
      Real.map_volume_mul_left (by norm_num : (1 / 15 : ℝ) ≠ 0)]
    norm_num
    rw [map_add_left_eq_self]
  have hr := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_cutMark
    (measurableSet_Ico (a := (1 / 3 : ℝ)) (b := (2 / 5 : ℝ)))
  rw [cutMark_preimage, hmap, Measure.restrict_smul, restrict_Ico_eq_restrict_Icc] at hr
  exact hr.symm

/-- Mapping the fresh coordinate preserves both its exact law and independence from the past. -/
theorem fresh_cutMark {Ω P : Type*} {full : MeasurableSpace Ω} {pastSpace : MeasurableSpace P}
    (prob : Measure Ω) (past : Ω → P) (mark : Ω → ℝ)
    (hmark : Measurable mark) (hlaw : prob.map mark = MainGroups.unitLaw)
    (hindep : IndepFun past mark prob) :
    prob.map (fun ω => cutMark (mark ω)) = splitLaw ∧
      IndepFun past (fun ω => cutMark (mark ω)) prob := by
  constructor
  · change prob.map (cutMark ∘ mark) = splitLaw
    rw [← Measure.map_map measurable_cutMark hmark, hlaw, unitLaw_map_cutMark]
  · simpa only [Function.comp_apply, id_eq] using hindep.comp measurable_id measurable_cutMark

end TailPacking.Endpoints
