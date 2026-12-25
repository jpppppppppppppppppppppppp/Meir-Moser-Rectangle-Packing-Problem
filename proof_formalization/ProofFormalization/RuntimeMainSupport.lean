import ProofFormalization.RuntimeMainProbability
import ProofFormalization.RuntimeSourceRows

/-! The predictable source-band restriction retains every nonzero actual main contribution. -/
namespace TailPacking.RuntimeMain

open Set PackingState Scheduling ConstructionRuntime ConstructionRuntimeMeasurability MainRows
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

def CoversPositiveSources (N : ℕ) (positions : Finset ℕ) : Prop :=
  ∀ index : ℕ,
    (N : ℝ) ^ (4 / 5 : ℝ) - 2 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (index : ℝ) →
    (index : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) → index ∈ positions

theorem inReferenceBand_of_source {N cursor index : ℕ}
    (hS : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hcursor : (1 : ℝ) ≤ cursor) (hfirst : cursor ≤ index)
    (hspan : (index : ℝ) ≤ (cursor : ℝ) + 3 * (cursor : ℝ) ^ (13 / 20 : ℝ))
    (hlower : (N : ℝ) ^ (4 / 5 : ℝ) - 2 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (index : ℝ))
    (hupper : (index : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)) :
    inReferenceBand N cursor := by
  let S := (N : ℝ) ^ (4 / 5 : ℝ)
  have hs0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hfirstReal : (cursor : ℝ) ≤ index := by exact_mod_cast hfirst
  have hB : (11 / 10 : ℝ) ^ (4 / 5 : ℝ) ≤ 11 / 10 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11 / 10)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_right hB hs0.le)
  constructor
  · by_contra hnot
    have hc : (cursor : ℝ) < (1 / 2 : ℝ) * S := lt_of_not_ge hnot
    have hcS : (cursor : ℝ) ≤ S := by linarith
    have hpow := (Real.rpow_le_rpow_of_exponent_le hcursor
      (by norm_num : (13 / 20 : ℝ) ≤ 3 / 4)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg cursor) hcS (by norm_num : (0 : ℝ) ≤ 3 / 4))
    have hroot : (40 : ℝ) ≤ S ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 40 ^ 4) hS
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      simpa only [Windows.fourth_root_fourth_power (by norm_num : (0 : ℝ) ≤ 40)] using h
    have hproduct : S ^ (1 / 4 : ℝ) * S ^ (3 / 4 : ℝ) = S := by
      rw [← Real.rpow_add hs0]
      norm_num
    have herr : 40 * S ^ (3 / 4 : ℝ) ≤ S := by
      have h := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hs0.le (3 / 4 : ℝ))
      rwa [hproduct] at h
    change S - 2 * S ^ (3 / 4 : ℝ) ≤ (index : ℝ) at hlower
    linarith [Real.rpow_pos_of_pos hs0 (3 / 4 : ℝ)]
  · change (cursor : ℝ) ≤ 2 * S
    linarith

theorem batch_positive_position_support {main : Set ℕ} {m first : ℕ} {a width : ℝ}
    (batch : MainRowBatch main m first a width) {N index : ℕ} {mark : ℝ}
    (hmember : index ∈ batch.members) (hmark : mark ∈ Ico (0 : ℝ) 1)
    (hpositive : 0 < MainGroups.positionLoad N index (first : ℝ) mark) :
    (N : ℝ) ^ (4 / 5 : ℝ) - 2 * ((N : ℝ) ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) ≤ (index : ℝ) ∧
      (index : ℝ) ≤ (11 / 10 : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hU := RuntimeGeometry.heightMark_bounds batch.height_scale mark
  have hmarked : heightMark first mark = MainGroups.clippedMark (first : ℝ) mark := by
    simp only [heightMark, MainGroups.clippedMark, MainGroups.markLength, unitMark_eq_of_mem hmark]
  rw [hmarked] at hU
  have hi := batch.marked_members_admissible hU.1 hU.2 index hmember
  have hN := Sources.positive_fractionalLoad_eligible N _ _ hpositive
  exact Sources.source_support_narrow index N hi.1 _ hN
    ((Windows.admissible_iff_profile _ _).mp hi).2

theorem batch_groupLoad_restrict {main : Set ℕ} {m first : ℕ} {a width : ℝ}
    (batch : MainRowBatch main m first a width) {N : ℕ} {mark : ℝ}
    (hmark : mark ∈ Ico (0 : ℝ) 1) (positions : Finset ℕ)
    (hcover : CoversPositiveSources N positions) :
    MainGroups.groupLoad N batch.members (first : ℝ) mark =
      MainGroups.groupLoad N (batch.members ∩ positions) (first : ℝ) mark := by
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro index hmember hnot
  apply le_antisymm _ (Jobs.fractionalLoad_nonneg _ _ _)
  by_contra hn
  have hs := batch_positive_position_support batch hmember hmark (lt_of_not_ge hn)
  exact hnot (Finset.mem_inter.mpr ⟨hmember, hcover index hs.1 hs.2⟩)

theorem batch_groupLoad_zero_outside_band {main : Set ℕ} {m first : ℕ} {a width : ℝ}
    (batch : MainRowBatch main m first a width) {N : ℕ} {mark : ℝ}
    (hmark : mark ∈ Ico (0 : ℝ) 1)
    (hS : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ)) (hnot : ¬ inReferenceBand N first) :
    MainGroups.groupLoad N batch.members (first : ℝ) mark = 0 := by
  apply Finset.sum_eq_zero
  intro index hmember
  apply le_antisymm _ (Jobs.fractionalLoad_nonneg _ _ _)
  by_contra hn
  have hs := batch_positive_position_support batch hmember hmark (lt_of_not_ge hn)
  have hb := batch.member_bounds hmember
  exact hnot (inReferenceBand_of_source hS batch.height_scale.large hb.1 hb.2.2.1 hs.1 hs.2)

theorem invariant_requested_load_eq_band {m horizon time N : ℕ} {sample : AdaptiveQueries.Sample}
    {a : ℝ} (invariant : RuntimeGeometry.Invariant m a (run m horizon time sample))
    (hmark : AdaptiveQueries.nextMark (runtimePolicy m horizon) time sample ∈ Ico (0 : ℝ) 1)
    (hS : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (positions : Finset ℕ) (hcover : CoversPositiveSources N positions) :
    QueryMainGroups.requestedGroupLoad (runtimeDecision m horizon) (members m horizon)
      (reference m horizon) (heightKey m horizon) N time sample =
    QueryMainGroups.requestedGroupLoad (runtimeDecision m horizon) (bandMembers m horizon N positions)
      (bandReference m horizon N) (heightKey m horizon) N time sample := by
  rw [requestedGroupLoad_eq_actual, band_load_eq_actual]
  by_cases hphase : (run m horizon time sample).phase = .height
  · obtain ⟨_, batch, hselected, _, _⟩ := invariant.readiness.height hphase
    by_cases hband : inReferenceBand N (run m horizon time sample).physical.cursor
    · simp only [stateBandMembers, stateBandReference, hband, ↓reduceIte, stateMembers, hphase, hselected]
      exact batch_groupLoad_restrict batch hmark positions hcover
    · simp only [stateBandMembers, stateBandReference, hband, ↓reduceIte, stateMembers, hphase, hselected,
        MainGroups.groupLoad, Finset.sum_empty]
      exact batch_groupLoad_zero_outside_band batch hmark hS hband
  · simp only [stateBandMembers, stateMembers, if_neg hphase]
    split <;> simp [MainGroups.groupLoad]

end
end TailPacking.RuntimeMain
