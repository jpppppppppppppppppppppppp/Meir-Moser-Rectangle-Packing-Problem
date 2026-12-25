import ProofFormalization.DustArea
import ProofFormalization.RowPacking

/-!
# Uniform bounds for the total heights of ordinary rows

Disjoint main batches charge their heights to a summable weight on their
actual indices. This is the weighted version of the manuscript's dyadic
counting argument; the bound is uniform in the number of rows processed.
-/

namespace TailPacking.GlobalBudgets

open Set Filter

noncomputable section

theorem finite_power_tail_bound (indices : Finset ℕ) {m p : ℝ}
    (hm : 1 ≤ m) (hp : 0 < p) (hindices : ∀ i ∈ indices, m ≤ (i : ℝ)) :
    (∑ i ∈ indices, (i : ℝ) ^ (-p - 1)) ≤ (1 + 1 / p) * m ^ (-p) := by
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have h := DustArea.finite_power_sum_bound indices hmpos hp hindices
  have hfirst : m ^ (-p - 1) ≤ m ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  calc
    _ ≤ m ^ (-p - 1) + m ^ (-p) / p := h
    _ ≤ m ^ (-p) + m ^ (-p) / p := by linarith
    _ = _ := by ring

theorem principal_row_height_sum (indices : Finset ℕ) (height : ℕ → ℝ) {m : ℝ}
    (hm : 1 ≤ m) (hindices : ∀ i ∈ indices, m ≤ (i : ℝ))
    (hheight : ∀ i ∈ indices, height i ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))) :
    (∑ i ∈ indices, height i) ≤ (11 / 2 : ℝ) * m ^ (-(1 / 4 : ℝ)) := by
  have h := finite_power_tail_bound indices hm (show (0 : ℝ) < 1 / 4 by norm_num) hindices
  norm_num at h
  calc
    _ ≤ ∑ i ∈ indices, (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Finset.sum_le_sum hheight
    _ = (11 / 10 : ℝ) * ∑ i ∈ indices, (i : ℝ) ^ (-(5 / 4 : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (11 / 10 : ℝ) * (5 * m ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

theorem main_batch_weight_lower (members : Finset ℕ) {S a : ℝ}
    (hS : 0 < S)
    (hcard : a * S ^ (1 / 2 : ℝ) ≤ (members.card : ℝ))
    (hmembers : ∀ i ∈ members, 0 < (i : ℝ) ∧ (i : ℝ) ≤ 2 * S) :
    a / (4 * S) ≤ ∑ i ∈ members, (i : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have htwo : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (-2 : ℝ) ≤ -(3 / 2 : ℝ) by norm_num)
    norm_num at h ⊢
    exact h
  have hterm : ∀ i ∈ members, (1 / 4 : ℝ) * S ^ (-(3 / 2 : ℝ)) ≤
      (i : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro i hi
    calc
      _ ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) * S ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hS.le _)
      _ = (2 * S) ^ (-(3 / 2 : ℝ)) := (Real.mul_rpow (by norm_num) hS.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (hmembers i hi).1 (hmembers i hi).2 (by norm_num)
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hscale := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ (1 / 4 : ℝ) * S ^ (-(3 / 2 : ℝ)) by positivity)
  have hpowers : S ^ (1 / 2 : ℝ) * S ^ (-(3 / 2 : ℝ)) = 1 / S := by
    rw [← Real.rpow_add hS]
    norm_num [Real.rpow_neg_one]
  have halgebra : a * S ^ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * S ^ (-(3 / 2 : ℝ))) =
      a / (4 * S) := by
    calc
      _ = (a / 4) * (S ^ (1 / 2 : ℝ) * S ^ (-(3 / 2 : ℝ))) := by ring
      _ = _ := by rw [hpowers]; ring
  rw [halgebra] at hscale
  exact hscale.trans hsum

theorem main_row_height_charge (members : Finset ℕ) {S a c H : ℝ}
    (hS : 0 < S) (ha : 0 < a) (hc : 0 ≤ c)
    (hcard : a * S ^ (1 / 2 : ℝ) ≤ (members.card : ℝ))
    (hmembers : ∀ i ∈ members, 0 < (i : ℝ) ∧ (i : ℝ) ≤ 2 * S)
    (hheight : H ≤ c / S) :
    H ≤ (4 * c / a) * ∑ i ∈ members, (i : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (main_batch_weight_lower members hS hcard hmembers)
    (show 0 ≤ 4 * c / a by positivity)
  have heq : (4 * c / a) * (a / (4 * S)) = c / S := by field_simp
  rw [heq] at h
  exact hheight.trans h

theorem main_row_height_sum {Row : Type*} [DecidableEq Row]
    (rows : Finset Row) (members : Row → Finset ℕ) (start height : Row → ℝ)
    {m a c : ℝ} (hm : 1 ≤ m) (ha : 0 < a) (hc : 0 ≤ c)
    (hdisjoint : Set.PairwiseDisjoint (↑rows) members)
    (hstart : ∀ r ∈ rows, 0 < start r)
    (hcard : ∀ r ∈ rows, a * (start r) ^ (1 / 2 : ℝ) ≤ ((members r).card : ℝ))
    (hmembers : ∀ r ∈ rows, ∀ i ∈ members r, m ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2 * start r)
    (hheight : ∀ r ∈ rows, height r ≤ c / start r) :
    (∑ r ∈ rows, height r) ≤ (12 * c / a) * m ^ (-(1 / 2 : ℝ)) := by
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hsum : (∑ r ∈ rows, height r) ≤
      (4 * c / a) * ∑ i ∈ rows.biUnion members, (i : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Finset.sum_biUnion hdisjoint, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    exact main_row_height_charge (members r) (hstart r hr) ha hc (hcard r hr)
      (fun i hi => ⟨hmpos.trans_le (hmembers r hr i hi).1, (hmembers r hr i hi).2⟩)
      (hheight r hr)
  have hind : ∀ i ∈ rows.biUnion members, m ≤ (i : ℝ) := by
    intro i hi
    obtain ⟨r, hr, hi⟩ := Finset.mem_biUnion.mp hi
    exact (hmembers r hr i hi).1
  have htail := finite_power_tail_bound (rows.biUnion members) hm
    (show (0 : ℝ) < 1 / 2 by norm_num) hind
  norm_num at htail
  have h := hsum.trans (mul_le_mul_of_nonneg_left htail (show 0 ≤ 4 * c / a by positivity))
  convert h using 1
  ring

/-- Each ordinary row is the root of two actual endpoint histories. The
bound includes waiting descendants as well as all cuts already performed.
An empty family has zero budget, so the general statement is non-strict. -/
theorem ordinary_endpoint_forest_budget {Row : Type*}
    (rows : Finset Row) (height endpoint theta : Row → ℝ)
    (left right : Row → RowPacking.EndpointHistory)
    (hheight : ∀ r ∈ rows, 0 < height r)
    (hendpoint : ∀ r ∈ rows, endpoint r ≤ (1 + Geometry.eta) * height r)
    (hleft : ∀ r ∈ rows, (left r).Valid)
    (hright : ∀ r ∈ rows, (right r).Valid)
    (hwidthLeft : ∀ r ∈ rows, (left r).width = height r)
    (hwidthRight : ∀ r ∈ rows, (right r).width = height r)
    (hheightLeft : ∀ r ∈ rows, (left r).height = theta r * endpoint r)
    (hheightRight : ∀ r ∈ rows, (right r).height = (1 - theta r) * endpoint r) :
    rows.sum (fun r => height r + (left r).cutHeightSum + (right r).cutHeightSum) ≤
        18 * rows.sum height ∧
      rows.sum (fun r => (left r).totalSemiperimeter + (right r).totalSemiperimeter) ≤
        55 * rows.sum height := by
  have hlocal : ∀ r ∈ rows,
      height r + (left r).cutHeightSum + (right r).cutHeightSum < 18 * height r ∧
      (left r).totalSemiperimeter + (right r).totalSemiperimeter < 55 * height r := by
    intro r hr
    exact RowPacking.EndpointHistory.ordinary_row_actual_budgets
      (hheight r hr) (hendpoint r hr) (left r) (right r)
      (hleft r hr) (hright r hr) (hwidthLeft r hr) (hwidthRight r hr)
      (hheightLeft r hr) (hheightRight r hr)
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r hr => (hlocal r hr).1.le)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r hr => (hlocal r hr).2.le)

def ordinaryHeightEnvelope (a c m : ℝ) : ℝ :=
  (12 * c / a) * m ^ (-(1 / 2 : ℝ)) + (11 / 2 : ℝ) * m ^ (-(1 / 4 : ℝ))

theorem ordinary_height_sum {Row : Type*} [DecidableEq Row]
    (mainRows : Finset Row) (members : Row → Finset ℕ) (start mainHeight : Row → ℝ)
    (principalSources : Finset ℕ) (principalHeight : ℕ → ℝ)
    {m a c : ℝ} (hm : 1 ≤ m) (ha : 0 < a) (hc : 0 ≤ c)
    (hdisjoint : Set.PairwiseDisjoint (↑mainRows) members)
    (hstart : ∀ r ∈ mainRows, 0 < start r)
    (hcard : ∀ r ∈ mainRows, a * (start r) ^ (1 / 2 : ℝ) ≤ ((members r).card : ℝ))
    (hmembers : ∀ r ∈ mainRows, ∀ i ∈ members r, m ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2 * start r)
    (hmainHeight : ∀ r ∈ mainRows, mainHeight r ≤ c / start r)
    (hprincipalIndices : ∀ i ∈ principalSources, m ≤ (i : ℝ))
    (hprincipalHeight : ∀ i ∈ principalSources,
      principalHeight i ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ))) :
    (∑ r ∈ mainRows, mainHeight r) + (∑ i ∈ principalSources, principalHeight i) ≤
      ordinaryHeightEnvelope a c m := by
  exact add_le_add
    (main_row_height_sum mainRows members start mainHeight hm ha hc hdisjoint
      hstart hcard hmembers hmainHeight)
    (principal_row_height_sum principalSources principalHeight hm hprincipalIndices hprincipalHeight)

theorem ordinaryHeightEnvelope_tendsto (a c : ℝ) :
    Tendsto (ordinaryHeightEnvelope a c) atTop (nhds 0) := by
  have hhalf := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  have hquarter := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  have hfirst := hhalf.const_mul (12 * c / a)
  have hsecond := hquarter.const_mul (11 / 2 : ℝ)
  simpa only [ordinaryHeightEnvelope, mul_zero, add_zero] using hfirst.add hsecond

/-- The threshold depends on the fixed row constants, but not on the number
of rows, the finite horizon, or the choices of random marks. -/
theorem eventually_endpoint_budget_small (a c : ℝ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      125 * ordinaryHeightEnvelope a c m < Reservoir.endpointBudget / 2 := by
  have ht := ((ordinaryHeightEnvelope_tendsto a c).comp tendsto_natCast_atTop_atTop).const_mul 125
  simp only [mul_zero] at ht
  have hpos : (0 : ℝ) < Reservoir.endpointBudget / 2 := by
    norm_num [Reservoir.endpointBudget]
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (ht.eventually_lt_const hpos)
  exact ⟨max 1 m₀, le_max_left _ _, fun m hm => hm₀ m ((le_max_right _ _).trans hm)⟩

end

end TailPacking.GlobalBudgets
