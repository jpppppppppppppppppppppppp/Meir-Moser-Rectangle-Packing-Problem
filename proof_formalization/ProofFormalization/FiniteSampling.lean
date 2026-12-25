import ProofFormalization.AdaptiveQueries
import ProofFormalization.PermutationConcentration

/-! Uniform finite sampling from the actual uniform real mark, including
permutations of an empty set. -/

namespace TailPacking.FiniteSampling

open MeasureTheory ProbabilityTheory

noncomputable section

local instance finMeasurableSpace (size : ℕ) : MeasurableSpace (Fin size) := ⊤

/-- Outside the support `[0,1)`, return index zero. -/
def unitToFin (size : ℕ) (hsize : 0 < size) (mark : ℝ) : Fin size :=
  if hmark : mark ∈ Set.Ico (0 : ℝ) 1 then
    ⟨⌊(size : ℝ) * mark⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hmark.1)).mpr
      (by simpa using (mul_lt_mul_of_pos_left hmark.2 (Nat.cast_pos.mpr hsize)))⟩
  else ⟨0, hsize⟩

theorem unitToFin_eq_iff (size : ℕ) (hsize : 0 < size) (index : Fin size)
    (mark : ℝ) (hmark : mark ∈ Set.Ico (0 : ℝ) 1) :
    unitToFin size hsize mark = index ↔
      (index : ℝ) / size ≤ mark ∧ mark < ((index : ℝ) + 1) / size := by
  have hsizeReal : (0 : ℝ) < size := Nat.cast_pos.mpr hsize
  simp only [unitToFin, dif_pos hmark, Fin.ext_iff]
  rw [Nat.floor_eq_iff (mul_nonneg hsizeReal.le hmark.1)]
  constructor <;> rintro ⟨hleft, hright⟩
  · exact ⟨(div_le_iff₀ hsizeReal).mpr (by simpa [mul_comm] using hleft),
      (lt_div_iff₀ hsizeReal).mpr (by simpa [mul_comm] using hright)⟩
  · exact ⟨by simpa [mul_comm] using (div_le_iff₀ hsizeReal).mp hleft,
      by simpa [mul_comm] using (lt_div_iff₀ hsizeReal).mp hright⟩

theorem cell_subset_unit (size : ℕ) (hsize : 0 < size) (index : Fin size) :
    Set.Ico ((index : ℝ) / size) (((index : ℝ) + 1) / size) ⊆
      Set.Ico (0 : ℝ) 1 := by
  have hsizeReal : (0 : ℝ) < size := Nat.cast_pos.mpr hsize
  intro mark hmark
  refine ⟨(div_nonneg (Nat.cast_nonneg _) hsizeReal.le).trans hmark.1, hmark.2.trans_le ?_⟩
  apply (div_le_iff₀ hsizeReal).mpr
  have hindex : index.val + 1 ≤ size := index.isLt
  simpa only [one_mul] using (show (index : ℝ) + 1 ≤ size by exact_mod_cast hindex)

theorem unitToFin_preimage_cell (size : ℕ) (hsize : 0 < size) (index : Fin size) :
    (unitToFin size hsize ⁻¹' {index}) ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico ((index : ℝ) / size) (((index : ℝ) + 1) / size) := by
  ext mark
  constructor
  · intro h
    exact (unitToFin_eq_iff size hsize index mark h.2).mp h.1
  · intro h
    have hmark := cell_subset_unit size hsize index h
    exact ⟨(unitToFin_eq_iff size hsize index mark hmark).mpr h, hmark⟩

theorem measurable_unitToFin (size : ℕ) (hsize : 0 < size) :
    Measurable (unitToFin size hsize) := by
  apply measurable_to_countable'
  intro index
  have heq : {mark | unitToFin size hsize mark = index} =
      Set.Ico ((index : ℝ) / size) (((index : ℝ) + 1) / size) ∪
        (if index.val = 0 then (Set.Ico (0 : ℝ) 1)ᶜ else ∅) := by
    ext mark
    by_cases hmark : mark ∈ Set.Ico (0 : ℝ) 1
    · simp only [Set.mem_setOf_eq, Set.mem_union]
      rw [unitToFin_eq_iff size hsize index mark hmark]
      by_cases hindex : index.val = 0 <;> simp [hindex, hmark]
    · have hcell : mark ∉ Set.Ico ((index : ℝ) / size) (((index : ℝ) + 1) / size) :=
        fun h => hmark (cell_subset_unit size hsize index h)
      simp only [Set.mem_setOf_eq, unitToFin, dif_neg hmark, Set.mem_union, hcell, false_or]
      by_cases hindex : index.val = 0 <;> simp [hindex, hmark, Fin.ext_iff, eq_comm]
  change MeasurableSet {mark | unitToFin size hsize mark = index}
  rw [heq]
  apply measurableSet_Ico.union
  split_ifs <;> measurability

theorem unitToFin_uniformLaw (size : ℕ) (hsize : 0 < size) :
    letI : Nonempty (Fin size) := ⟨⟨0, hsize⟩⟩
    AdaptiveQueries.uniformLaw.map (unitToFin size hsize) =
      (PMF.uniformOfFintype (Fin size)).toMeasure := by
  letI : Nonempty (Fin size) := ⟨⟨0, hsize⟩⟩
  apply Measure.ext_of_singleton
  intro index
  rw [Measure.map_apply (measurable_unitToFin size hsize) (measurableSet_singleton _)]
  rw [AdaptiveQueries.uniformLaw, Measure.restrict_apply
    ((measurable_unitToFin size hsize) (measurableSet_singleton _))]
  rw [unitToFin_preimage_cell, Real.volume_Ico, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), PMF.uniformOfFintype_apply, Fintype.card_fin]
  have hsizeReal : (0 : ℝ) < size := Nat.cast_pos.mpr hsize
  have hcell : ((index : ℝ) + 1) / size - (index : ℝ) / size = 1 / size := by ring
  rw [hcell, ENNReal.ofReal_div_of_pos hsizeReal]
  simp

/-- The enumeration is fixed before sampling. No random choice is hidden in it. -/
def sampleFinite (Value : Type*) [Fintype Value] [Nonempty Value] (mark : ℝ) : Value :=
  (Fintype.equivFin Value).symm (unitToFin (Fintype.card Value) Fintype.card_pos mark)

theorem measurable_sampleFinite (Value : Type*) [Fintype Value] [Nonempty Value]
    [MeasurableSpace Value] : Measurable (sampleFinite Value) := by
  exact (measurable_of_finite (Fintype.equivFin Value).symm).comp
    (measurable_unitToFin (Fintype.card Value) Fintype.card_pos)

theorem uniform_fin_equiv (Value : Type*) [Fintype Value] [Nonempty Value]
    [MeasurableSpace Value] [MeasurableSingletonClass Value] :
    ((PMF.uniformOfFintype (Fin (Fintype.card Value))).toMeasure).map
      (Fintype.equivFin Value).symm = (PMF.uniformOfFintype Value).toMeasure := by
  apply Measure.ext_of_singleton
  intro value
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hpreimage : (Fintype.equivFin Value).symm ⁻¹' {value} =
      {Fintype.equivFin Value value} := by
    ext index
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Equiv.symm_apply_eq (Fintype.equivFin Value)
  rw [hpreimage, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]

theorem sampleFinite_uniformLaw (Value : Type*) [Fintype Value] [Nonempty Value]
    [MeasurableSpace Value] [MeasurableSingletonClass Value] :
    AdaptiveQueries.uniformLaw.map (sampleFinite Value) =
      (PMF.uniformOfFintype Value).toMeasure := by
  change AdaptiveQueries.uniformLaw.map
    ((Fintype.equivFin Value).symm ∘ unitToFin (Fintype.card Value) Fintype.card_pos) = _
  rw [← Measure.map_map (measurable_of_finite _)
    (measurable_unitToFin (Fintype.card Value) Fintype.card_pos),
    unitToFin_uniformLaw, uniform_fin_equiv]

local instance permutationMeasurableSpace (size : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin size)) := ⊤

def samplePermutation (size : ℕ) (mark : ℝ) : Equiv.Perm (Fin size) :=
  sampleFinite (Equiv.Perm (Fin size)) mark

theorem measurable_samplePermutation (size : ℕ) : Measurable (samplePermutation size) :=
  measurable_sampleFinite _

theorem samplePermutation_uniformLaw (size : ℕ) :
    AdaptiveQueries.uniformLaw.map (samplePermutation size) =
      PermutationConcentration.permutationLaw size :=
  sampleFinite_uniformLaw _

/-- The empty bin has one permutation and therefore needs no exceptional probability law. -/
theorem samplePermutation_empty (mark : ℝ) :
    samplePermutation 0 mark = Equiv.refl (Fin 0) := by
  exact Subsingleton.elim _ _

theorem adaptive_permutation_uniformLaw (policy : AdaptiveQueries.Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time size : ℕ)
    (hfresh : AdaptiveQueries.FreshAt policy time) :
    AdaptiveQueries.sampleLaw.map
      (fun sample => samplePermutation size (AdaptiveQueries.nextMark policy time sample)) =
        PermutationConcentration.permutationLaw size := by
  change AdaptiveQueries.sampleLaw.map
    (samplePermutation size ∘ AdaptiveQueries.nextMark policy time) = _
  rw [← Measure.map_map (measurable_samplePermutation size)
    (AdaptiveQueries.measurable_nextMark policy hmeas time),
    AdaptiveQueries.nextMark_uniformLaw policy hmeas time hfresh, samplePermutation_uniformLaw]

theorem history_indep_adaptive_permutation (policy : AdaptiveQueries.Policy)
    (hmeas : ∀ time, Measurable (policy time)) (time size : ℕ)
    (hfresh : AdaptiveQueries.FreshAt policy time) :
    IndepFun (AdaptiveQueries.history policy time)
      (fun sample => samplePermutation size (AdaptiveQueries.nextMark policy time sample))
      AdaptiveQueries.sampleLaw :=
  (AdaptiveQueries.history_indep_nextMark policy hmeas time hfresh).comp measurable_id
    (measurable_samplePermutation size)

end
end TailPacking.FiniteSampling
