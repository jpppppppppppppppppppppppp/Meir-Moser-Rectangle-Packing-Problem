import ProofFormalization.MainRows
import ProofFormalization.WindowAsymptotics

/-!
# Materializing any admissible inherited row

The small-height estimates and the natural-width invariant imply all fields
of `ProcessedRow`, including its endpoint estimate. No endpoint bound or
width-margin certificate is required as an additional input.
-/

namespace TailPacking.InheritedRows

open Set Filter

noncomputable section

structure InheritedScale (H : ℝ) : Prop where
  window : H ≤ 1 / (40 : ℝ) ^ 4
  widths : 2 * H ^ (1 / 4 : ℝ) ≤ Geometry.eta
  endpoint : 64 * H ^ (1 / 20 : ℝ) ≤ Geometry.eta
  cardinality : 32 * H ^ (11 / 20 : ℝ) + 2 * H ^ (1 / 4 : ℝ) + H ^ (3 / 4 : ℝ) ≤ 1 / 10

/-- There is one small-height threshold for every inherited row, independent
of its width, source, allocation or previous history. -/
theorem eventually_inheritedScale : ∀ᶠ H : ℝ in nhds 0, InheritedScale H := by
  have hp (p : ℝ) (hp : 0 < p) : Tendsto (fun H : ℝ => H ^ p) (nhds 0) (nhds 0) := by
    simpa only [Real.zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  have hwidths : Tendsto (fun H : ℝ => 2 * H ^ (1 / 4 : ℝ)) (nhds 0) (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hp (1 / 4) (by norm_num))
  have hendpoint : Tendsto (fun H : ℝ => 64 * H ^ (1 / 20 : ℝ)) (nhds 0) (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hp (1 / 20) (by norm_num))
  have hcard : Tendsto (fun H : ℝ => 32 * H ^ (11 / 20 : ℝ) + 2 * H ^ (1 / 4 : ℝ) + H ^ (3 / 4 : ℝ))
      (nhds 0) (nhds 0) := by
    simpa using ((tendsto_const_nhds.mul (hp (11 / 20) (by norm_num))).add hwidths).add
      (hp (3 / 4) (by norm_num))
  have heta : (0 : ℝ) < Geometry.eta := by norm_num [Geometry.eta]
  filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40 ^ 4),
    hwidths.eventually (gt_mem_nhds heta), hendpoint.eventually (gt_mem_nhds heta),
    hcard.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with H hw hwidth hend hcard
  exact ⟨hw.le, hwidth.le, hend.le, hcard.le⟩

theorem exists_inherited_threshold : ∃ delta : ℝ, 0 < delta ∧
    ∀ H : ℝ, 0 < H → H < delta → InheritedScale H := by
  obtain ⟨delta, hd, hdelta⟩ := Metric.eventually_nhds_iff.mp eventually_inheritedScale
  exact ⟨delta, hd, fun H hH hHd => hdelta (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hH] using hHd)⟩

def inheritedDemand (W H : ℝ) : ℕ :=
  Geometry.rowDemand W ((1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)) (Windows.largestAdmissibleWidth H)

theorem admissible_width_between_extrema {H : ℝ} (hH : 0 < H) (hsmall : H ≤ 1 / (40 : ℝ) ^ 4)
    {n : ℕ} (hn : n ∈ Windows.admissible H) :
    Windows.smallestAdmissibleWidth H ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ Windows.largestAdmissibleWidth H := by
  have he := Windows.uniform_window_estimates H hH hsmall
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have hmin := Nat.sInf_mem he.nonempty
  have hmin0 : (0 : ℝ) < (sInf (Windows.admissible H) : ℕ) := by
    exact_mod_cast (show 0 < (sInf (Windows.admissible H) : ℕ) by have := hmin.1; omega)
  constructor
  · apply one_div_le_one_div_of_le hn0
    exact_mod_cast le_csSup he.finite.bddAbove hn
  · apply one_div_le_one_div_of_le hmin0
    exact_mod_cast Nat.sInf_le hn

theorem width_certificates {H : ℝ} (hH : 0 < H) (hscale : InheritedScale H) :
    H / 2 ≤ Windows.largestAdmissibleWidth H ∧
      0 < Windows.largestAdmissibleWidth H ∧
      Windows.largestAdmissibleWidth H ≤ H - (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ∧
      ∀ n ∈ Windows.admissible H, (1 - Geometry.eta) * H ≤ 1 / (n : ℝ) := by
  have he := Windows.uniform_window_estimates H hH hscale.window
  have hex := Windows.admissible_extreme_widths H hH hscale.window
  have hsmall := hscale.widths
  have hmul := mul_le_mul_of_nonneg_right hsmall hH.le
  have hmax : H / 2 ≤ Windows.largestAdmissibleWidth H := by
    dsimp [Geometry.eta] at *
    nlinarith [hex.1, hex.2.1]
  refine ⟨hmax, by linarith, hex.2.2.1, ?_⟩
  intro n hn
  have hwidth := (he.width_bounds n hn).1
  nlinarith

theorem inherited_demand_bounds {W H : ℝ} (hH : 0 < H) (hW : H ≤ W)
    (hscale : InheritedScale H) :
    1 ≤ inheritedDemand W H ∧ ⌊W / H⌋₊ ≤ inheritedDemand W H ∧
      (inheritedDemand W H : ℝ) ≤ 2 * W / H := by
  have hw := width_certificates hH hscale
  have hr : 0 ≤ (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) := by positivity
  have hfit : 0 ≤ W - (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) := by linarith [hw.2.1, hw.2.2.1]
  exact ⟨Geometry.row_demand_positive hH hW hr hw.2.1 hw.2.2.1,
    Geometry.row_demand_floor_lower_bound hH hW hr hw.2.1 hw.2.2.1,
    Geometry.row_demand_upper_bound hH hr hfit hw.1⟩

theorem inherited_demand_natural_bound {W H : ℝ} (hH : 0 < H) (hW : H ≤ W)
    (hscale : InheritedScale H) (hnatural : W ≤ 16 * H ^ (4 / 5 : ℝ)) :
    (inheritedDemand W H : ℝ) ≤ 32 * H ^ (-(1 / 5 : ℝ)) := by
  have hk := (inherited_demand_bounds hH hW hscale).2.2
  have hkH := (le_div_iff₀ hH).mp hk
  have hpower : H ^ (-(1 / 5 : ℝ)) * H = H ^ (4 / 5 : ℝ) := by
    nth_rw 2 [← Real.rpow_one H]
    rw [← Real.rpow_add hH]
    norm_num
  apply (mul_le_mul_iff_left₀ hH).mp
  nlinarith

/-- The actual endpoint estimate for every admissible selection. Arbitrary
nonconsecutive indices are allowed; no randomness is used in this lemma. -/
theorem inherited_endpoint_bounds {W H : ℝ} (hH : 0 < H) (hW : H ≤ W)
    (hscale : InheritedScale H) (hnatural : W ≤ 16 * H ^ (4 / 5 : ℝ))
    (indices : ℕ → ℕ) (hadmissible : ∀ j < inheritedDemand W H, indices j ∈ Windows.admissible H) :
    (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) ≤
      W - RowPacking.rowOffset (fun j => tileWidth (indices j) false) (inheritedDemand W H) ∧
    W - RowPacking.rowOffset (fun j => tileWidth (indices j) false) (inheritedDemand W H) ≤
      (1 + Geometry.eta) * H := by
  have hw := width_certificates hH hscale
  have hext := Windows.admissible_extreme_widths H hH hscale.window
  have hr : 0 ≤ (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) := by positivity
  have hfit : 0 ≤ W - (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) := by linarith [hw.2.1, hw.2.2.1]
  have hendpoint := RowPacking.floor_row_endpoint_bounds indices W _ (Windows.smallestAdmissibleWidth H)
    (Windows.largestAdmissibleWidth H) hw.2.1 hfit
    (fun j hj => (admissible_width_between_extrema hH hscale.window (hadmissible j hj)).1)
    (fun j hj => (admissible_width_between_extrema hH hscale.window (hadmissible j hj)).2)
  have hk := (inherited_demand_bounds hH hW hscale).2.2
  have hkH := (le_div_iff₀ hH).mp hk
  have hproduct := mul_le_mul_of_nonneg_right hkH (show 0 ≤ 2 * H ^ (1 / 4 : ℝ) by positivity)
  have hWproduct := mul_le_mul_of_nonneg_right hnatural (show 0 ≤ 4 * H ^ (1 / 4 : ℝ) by positivity)
  have hscaleProduct := mul_le_mul_of_nonneg_right hscale.endpoint hH.le
  have hpowerQuarter : H * H ^ (1 / 4 : ℝ) = H ^ (5 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one H]
    rw [← Real.rpow_add hH]
    norm_num
  have hpowerSmall : H ^ (4 / 5 : ℝ) * H ^ (1 / 4 : ℝ) = H ^ (1 / 20 : ℝ) * H := by
    nth_rw 4 [← Real.rpow_one H]
    rw [← Real.rpow_add hH, ← Real.rpow_add hH]
    norm_num
  have hvariation := mul_le_mul_of_nonneg_left hext.2.2.2 (Nat.cast_nonneg (inheritedDemand W H))
  refine ⟨hendpoint.1, ?_⟩
  have hmiddle : (inheritedDemand W H : ℝ) * (2 * H ^ (5 / 4 : ℝ)) ≤
      4 * W * H ^ (1 / 4 : ℝ) := by nlinarith
  have hlast : 4 * W * H ^ (1 / 4 : ℝ) ≤ Geometry.eta * H := by nlinarith
  have hupper := hendpoint.2
  change W - RowPacking.rowOffset (fun j => tileWidth (indices j) false) (inheritedDemand W H) <
    (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ) + Windows.largestAdmissibleWidth H +
    (inheritedDemand W H : ℝ) * (Windows.largestAdmissibleWidth H - Windows.smallestAdmissibleWidth H) at hupper
  nlinarith [hw.2.2.1]

/-- Every admissible, distinct allocation materializes the exact processed
row used by the endpoint history and the global state operations. -/
def materializeInheritedRow {W H : ℝ} (hH : 0 < H) (hW : H ≤ W)
    (hscale : InheritedScale H) (hnatural : W ≤ 16 * H ^ (4 / 5 : ℝ))
    (indices : ℕ → ℕ) (hadmissible : ∀ j < inheritedDemand W H, indices j ∈ Windows.admissible H)
    (hdistinct : Set.InjOn indices (Set.Iio (inheritedDemand W H))) : RowPacking.ProcessedRow := by
  have hw := width_certificates hH hscale
  refine ⟨W, H, Windows.largestAdmissibleWidth H, indices, hH, hW, hw.2.1, hw.2.2.1,
    ?_, hdistinct, ?_, ?_, ?_, (inherited_endpoint_bounds hH hW hscale hnatural indices hadmissible).2⟩
  · intro j hj
    have hn := (hadmissible j hj).1
    omega
  · intro j hj
    exact hw.2.2.2 _ (hadmissible j hj)
  · intro j hj
    exact (admissible_width_between_extrema hH hscale.window (hadmissible j hj)).2
  · intro j hj
    have hprof := (Windows.admissible_iff_profile H (indices j)).mp (hadmissible j hj)
    change 1 / ((indices j + 1 : ℕ) : ℝ) ≤ H
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (indices j)) (-(5 / 4 : ℝ)), hprof.2.1]


/-- An individual job never asks for more indices than its entire admissible
window contains. This follows from the different powers `1/5` and `3/4`. -/
theorem demand_le_window_card {W H : ℝ} (hH : 0 < H) (hW : H ≤ W)
    (hscale : InheritedScale H) (hnatural : W ≤ 16 * H ^ (4 / 5 : ℝ)) :
    inheritedDemand W H ≤ (Windows.admissible H).ncard := by
  have he := Windows.uniform_window_estimates H hH hscale.window
  have hk := inherited_demand_natural_bound hH hW hscale hnatural
  have hcard := (abs_le.mp he.card_error).1
  have hrecpow (p : ℝ) : (1 / H) ^ p = H ^ (-p) := by
    rw [one_div, Real.inv_rpow hH.le, Real.rpow_neg hH.le]
  rw [hrecpow, hrecpow] at hcard
  have hP : 0 < H ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hH _
  have hcardMul := mul_le_mul_of_nonneg_right hcard hP.le
  have hkMul := mul_le_mul_of_nonneg_right hk hP.le
  have hcancel : H ^ (-(3 / 4 : ℝ)) * H ^ (3 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hH]
    norm_num
  have hquarter : H ^ (-(1 / 2 : ℝ)) * H ^ (3 / 4 : ℝ) = H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hH]
    norm_num
  have hdemand : H ^ (-(1 / 5 : ℝ)) * H ^ (3 / 4 : ℝ) = H ^ (11 / 20 : ℝ) := by
    rw [← Real.rpow_add hH]
    norm_num
  have hreal : (inheritedDemand W H : ℝ) ≤ ((Windows.admissible H).ncard : ℝ) := by
    apply (mul_le_mul_iff_left₀ hP).mp
    nlinarith [hscale.cardinality]
  exact_mod_cast hreal

/-- An actual sorted admissible selection exists even before any global
allocation rule is considered. Global quotas may choose any other distinct
selection; `materializeInheritedRow` applies to all of them. -/
def defaultInheritedRow {W H : ℝ} (hH : 0 < H) (hW : H ≤ W)
    (hscale : InheritedScale H) (hnatural : W ≤ 16 * H ^ (4 / 5 : ℝ)) : RowPacking.ProcessedRow := by
  let he := Windows.uniform_window_estimates H hH hscale.window
  let candidates := he.finite.toFinset
  have hcard : inheritedDemand W H ≤ candidates.card := by
    have h := demand_le_window_card hH hW hscale hnatural
    rwa [Set.ncard_eq_toFinset_card _ he.finite] at h
  refine materializeInheritedRow hH hW hscale hnatural (MainRows.orderedIndices candidates) ?_ ?_
  · intro j hj
    exact he.finite.mem_toFinset.mp (MainRows.orderedIndices_mem candidates (hj.trans_le hcard))
  · intro i hi j hj hij
    exact MainRows.orderedIndices_injective candidates (hi.trans_le hcard) (hj.trans_le hcard) hij

theorem defaultInheritedRow_dimensions {W H : ℝ} (hH : 0 < H) (hW : H ≤ W)
    (hscale : InheritedScale H) (hnatural : W ≤ 16 * H ^ (4 / 5 : ℝ)) :
    (defaultInheritedRow hH hW hscale hnatural).W = W ∧
      (defaultInheritedRow hH hW hscale hnatural).H = H ∧
      (defaultInheritedRow hH hW hscale hnatural).demand = inheritedDemand W H := by
  exact ⟨rfl, rfl, rfl⟩

theorem admissible_index_large {H : ℝ} (hscale : InheritedScale H) {n : ℕ}
    (hn : n ∈ Windows.admissible H) : 16 ≤ n := by
  have hprof := (Windows.admissible_iff_profile H n).mp hn
  have hrec : 1 / ((n : ℝ) + 1) ≤ H := by
    linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-(5 / 4 : ℝ)), hprof.2.1]
  by_contra hnot
  have hn16 : (n : ℝ) + 1 ≤ 16 := by exact_mod_cast (show n + 1 ≤ 16 by omega)
  have hlow : (1 / 16 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hn16
  have hsmall := hscale.window
  norm_num at hsmall
  linarith

theorem inherited_principal_geometry {H : ℝ} (hscale : InheritedScale H) {n : ℕ}
    (hn : n ∈ Windows.admissible H) :
    let g := H - 1 / ((n : ℝ) + 1)
    0 < g ∧ g < 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 16 * g ^ (4 / 5 : ℝ) := by
  have hprof := (Windows.admissible_iff_profile H n).mp hn
  exact RowPacking.principal_natural_width_closure (admissible_index_large hscale hn)
    hprof.2.1 hprof.2.2

/-- Starting the materialized row in a real global state preserves its exact
partition and interior disjointness. The remaining inputs concern only the
old state's position and globally fresh labels, not local geometry. -/
theorem materialized_row_start_valid {side W H : ℝ} {state : PackingState.State}
    (hvalid : state.Valid side) (parent : PackingState.PieceId) (hparent : parent ∈ state.active)
    (hH : 0 < H) (hW : H ≤ W) (hscale : InheritedScale H) (hnatural : W ≤ 16 * H ^ (4 / 5 : ℝ))
    (indices : ℕ → ℕ) (hadmissible : ∀ j < inheritedDemand W H, indices j ∈ Windows.admissible H)
    (hdistinct : Set.InjOn indices (Set.Iio (inheritedDemand W H)))
    (x y : ℝ) (swapped : Bool) (endpointId : ℕ)
    (hgeometry : (state.rectangles parent).region = AffineBoxes.mapPoint x y swapped '' RowPacking.rowSet W H)
    (hfresh : ∀ tag : PackingState.RowOperation.Tags
      (PackingState.RowOperation.PrescribedRow.ofProcessed
        (materializeInheritedRow hH hW hscale hnatural indices hadmissible hdistinct)),
      PackingState.RowOperation.labels _ endpointId tag ∉ state.active.erase parent) :
    (PackingState.RowOperation.start state parent
      (PackingState.RowOperation.PrescribedRow.ofProcessed
        (materializeInheritedRow hH hW hscale hnatural indices hadmissible hdistinct))
      x y swapped endpointId).Valid side := by
  exact PackingState.RowOperation.start_valid hvalid parent hparent _ x y swapped endpointId hgeometry hfresh

end

end TailPacking.InheritedRows
