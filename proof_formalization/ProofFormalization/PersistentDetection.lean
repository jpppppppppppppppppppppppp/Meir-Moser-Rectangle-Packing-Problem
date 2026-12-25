import Mathlib.MeasureTheory.Measure.Real

/-! A persistent bad event inherits a uniform fixed-time detection bound.
This is the elementary increasing-union form of the liminf/Fatou argument. -/
namespace TailPacking.PersistentDetection

open Set MeasureTheory
open scoped ENNReal

variable {Sample : Type*} [MeasurableSpace Sample]

theorem measure_eventually_always_le (law : Measure Sample) (events : ℕ → Set Sample)
    (budget : ℝ≥0∞) (hbound : ∀ time, law (events time) ≤ budget) :
    law {sample | ∃ first, ∀ time, first ≤ time → sample ∈ events time} ≤ budget := by
  let persistent : ℕ → Set Sample := fun first => {sample | ∀ time, first ≤ time → sample ∈ events time}
  have hmono : Monotone persistent := by
    intro first later horder sample hs time htime
    exact hs time (horder.trans htime)
  have hevent : {sample | ∃ first, ∀ time, first ≤ time → sample ∈ events time} = ⋃ first, persistent first := by
    ext sample
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, persistent]
  rw [hevent, hmono.measure_iUnion]
  apply iSup_le
  intro first
  exact (measure_mono (show persistent first ⊆ events first from fun _ hs => hs first le_rfl)).trans (hbound first)

theorem measure_of_persistent_detection_le (law : Measure Sample) (bad : Set Sample)
    (events : ℕ → Set Sample) (budget : ℝ≥0∞)
    (hdetection : ∀ sample ∈ bad, ∃ first, ∀ time, first ≤ time → sample ∈ events time)
    (hbound : ∀ time, law (events time) ≤ budget) : law bad ≤ budget :=
  (measure_mono hdetection).trans (measure_eventually_always_le law events budget hbound)

theorem measureReal_of_persistent_detection_le (law : Measure Sample) [IsFiniteMeasure law]
    (bad : Set Sample) (events : ℕ → Set Sample) (budget : ℝ) (hbudget : 0 ≤ budget)
    (hdetection : ∀ sample ∈ bad, ∃ first, ∀ time, first ≤ time → sample ∈ events time)
    (hbound : ∀ time, law.real (events time) ≤ budget) : law.real bad ≤ budget := by
  have h := measure_of_persistent_detection_le law bad events (ENNReal.ofReal budget) hdetection (fun time => by
    have ht := ENNReal.ofReal_le_ofReal (hbound time)
    rw [ofReal_measureReal] at ht
    exact ht)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal hbudget] using hr

end TailPacking.PersistentDetection
