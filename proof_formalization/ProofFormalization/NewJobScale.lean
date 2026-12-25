import ProofFormalization.EndpointPlacementData
import ProofFormalization.RegistryGeometry

/-!
# Smallness and future deadlines for newly created jobs

The numerical creation bound is uniform over all row members and all split
marks. It yields both the analytic small-height regime and a strictly future
first admissible index, preventing same-time cascades.
-/

namespace TailPacking.NewJobScale

open Set Filter PackingState Scheduling

noncomputable section

theorem creation_bound_implies_early {N i : ℕ} {H : ℝ}
    (hcreated : (N : ℝ) * H ≤ (3 / 4 : ℝ)) (hi : i ∈ Windows.admissible H) :
    (N : ℝ) ≤ (3 / 4 : ℝ) * i := by
  have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by have := hi.1; omega)
  have hlower := (Sources.windowFunction_one_lower i hi.1).trans hi.2.1
  have hproduct : 1 ≤ (i : ℝ) * H := by
    have h := (div_le_iff₀ hipos).mp hlower
    nlinarith
  have hleft := mul_le_mul_of_nonneg_left hproduct (Nat.cast_nonneg N)
  have hright := mul_le_mul_of_nonneg_left hcreated (Nat.cast_nonneg i)
  nlinarith

theorem window_first_after_creation {N : ℕ} (hN : 1 ≤ N) {H : ℝ}
    (hwindow : (Windows.admissible H).Nonempty) (hcreated : (N : ℝ) * H ≤ (3 / 4 : ℝ)) :
    N < Jobs.windowFirst H := by
  have hfirst : Jobs.windowFirst H ∈ Windows.admissible H := Nat.sInf_mem hwindow
  exact Scheduling.created_job_acts_strictly_later hN (creation_bound_implies_early hcreated hfirst)

theorem inverse_scale_after_creation {N : ℕ} {H : ℝ} (hH : 0 < H)
    (hcreated : (N : ℝ) * H ≤ (3 / 4 : ℝ)) : (N : ℝ) < 1 / H := by
  apply (lt_div_iff₀ hH).mpr
  linarith

theorem eventually_principal_creation_bound :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, N ≤ i → ∀ H : ℝ,
      H ≤ (11 / 10 : ℝ) * (i : ℝ) ^ (-(5 / 4 : ℝ)) → (N : ℝ) * H ≤ (3 / 4 : ℝ) := by
  have ht := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul (11 / 10 : ℝ)
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 3 / 4 by norm_num), eventually_ge_atTop 1]
    with N hsmall hN
  change (11 / 10 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) < 3 / 4 at hsmall
  intro i hi H hH
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hpower := Real.rpow_le_rpow_of_nonpos hnpos hNi (show -(5 / 4 : ℝ) ≤ 0 by norm_num)
  have hupper := hH.trans (mul_le_mul_of_nonneg_left hpower (by norm_num : (0 : ℝ) ≤ 11 / 10))
  have hprod := mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg N)
  have hp : (N : ℝ) * (N : ℝ) ^ (-(5 / 4 : ℝ)) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h := Real.rpow_add hnpos 1 (-(5 / 4 : ℝ))
    norm_num at h
    exact h.symm
  nlinarith

theorem endpoint_creation_bound {N : ℕ} {H endpoint child : ℝ}
    (hparent : (N : ℝ) * H ≤ (11 / 10 : ℝ))
    (hendpoint : endpoint ≤ (1 + Geometry.eta) * H)
    (hchild : child ≤ (2 / 3 : ℝ) * endpoint) :
    (N : ℝ) * child ≤ (737 / 1000 : ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_left hchild (Nat.cast_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_left hendpoint (Nat.cast_nonneg N)
  norm_num [Geometry.eta] at h₂
  nlinarith

/-- One threshold supplies the actual small-height conditions and nonempty
retained complete-bin window for every newly created natural job. -/
theorem eventually_new_job_scale :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∀ H : ℝ, 0 < H → (N : ℝ) * H ≤ (3 / 4 : ℝ) →
        InheritedRows.InheritedScale H ∧ (Bins.retainedWindow m H).Nonempty ∧ N < Jobs.windowFirst H := by
  obtain ⟨delta, hdelta, hscale⟩ := InheritedRows.exists_inherited_threshold
  obtain ⟨S₀, hretained⟩ := Bins.eventually_retainedWindow_nonempty
  have hinv := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hinv.eventually_lt_const hdelta)
  let N₀ : ℕ := max 1 (max N₁ ⌈S₀⌉₊)
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro N hN m hm hmN H hH hcreated
  have hNpos : 1 ≤ N := (le_max_left _ _).trans hN
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN₁bound : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNceil : ⌈S₀⌉₊ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hNdelta := hN₁ N hN₁bound
  change (N : ℝ) ^ (-(1 : ℝ)) < delta at hNdelta
  rw [Real.rpow_neg_one] at hNdelta
  have hHN : H < 1 / (N : ℝ) := by
    apply (lt_div_iff₀ hnpos).mpr
    nlinarith
  have hHdelta : H < delta := hHN.trans (by simpa only [one_div] using hNdelta)
  have hs : (N : ℝ) < 1 / H := inverse_scale_after_creation hH hcreated
  have hSbound : S₀ ≤ 1 / H := (Nat.le_ceil S₀).trans ((by exact_mod_cast hNceil : (⌈S₀⌉₊ : ℝ) ≤ N).trans hs.le)
  have hms : (m : ℝ) ≤ 1 / H := (by exact_mod_cast hmN : (m : ℝ) ≤ N).trans hs.le
  have hret : (Bins.retainedWindow m H).Nonempty := by
    simpa only [one_div_one_div] using hretained (1 / H) hSbound m hm hms
  have hscaleH := hscale H hH hHdelta
  have hwindow := (Windows.uniform_window_estimates H hH hscaleH.window).nonempty
  exact ⟨hscaleH, hret, window_first_after_creation hNpos hwindow hcreated⟩

theorem eventually_inherited_new_jobs_creation_bound :
    ∀ᶠ N : ℕ in atTop, ∀ (state : State) (forbidden : Finset PieceId) (parent : PieceId)
      (row : RowOperation.PrescribedRow) (x y : ℝ) (swapped : Bool) (theta : ℝ)
      (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)),
      (∀ j < row.demand, N ≤ row.indices j) → (N : ℝ) * row.H ≤ (11 / 10 : ℝ) →
      row.endpoint ≤ (1 + Geometry.eta) * row.H →
      (RowOperation.startAndSplit state forbidden parent row x y swapped theta (by linarith) (by linarith)).JobGeometry →
      ∀ key ∈ RowOperation.newJobs state forbidden parent row x y swapped,
        (N : ℝ) * ((RowOperation.startAndSplit state forbidden parent row x y swapped theta
          (by linarith) (by linarith)).rectangles key).shortSide ≤ (3 / 4 : ℝ) := by
  filter_upwards [eventually_principal_creation_bound] with N hprincipal
  intro state forbidden parent row x y swapped theta htLower htUpper hindices hparent hendpoint hgeometry key hkey
  have hdimensions := RowOperation.startAndSplit_children_dimensions state forbidden parent row x y swapped
    theta htLower htUpper hendpoint
  have hchildren := endpoint_child_short_bounds row.endpoint theta row.endpoint_positive.le htLower htUpper
  change key ∈ rowNewJobs row (RowOperation.childBase state forbidden parent row x y swapped) at hkey
  rw [mem_rowNewJobs] at hkey
  rcases hkey with ⟨j, rfl⟩ | rfl | rfl
  · have hactive : PieceId.principal (row.indices j) ∈
        (RowOperation.startAndSplit state forbidden parent row x y swapped theta (by linarith) (by linarith)).active := by
      rw [RowOperation.startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ _ (by trivial)]
      exact Or.inr ((mem_rowNewJobs row _ _).mpr (Or.inl ⟨j, rfl⟩))
    exact hprincipal (row.indices j) (hindices j j.isLt) _ (hgeometry.principal_gap_profile hactive).2
  · have hd := congrArg Prod.snd hdimensions.1
    dsimp only at hd
    rw [hd]
    exact (endpoint_creation_bound hparent hendpoint hchildren.1).trans (by norm_num)
  · have hd := congrArg Prod.snd hdimensions.2
    dsimp only at hd
    rw [hd]
    exact (endpoint_creation_bound hparent hendpoint hchildren.2).trans (by norm_num)

theorem eventually_main_new_jobs_creation_bound :
    ∀ᶠ N : ℕ in atTop, ∀ (state : State) (forbidden : Finset PieceId)
      (row : RowOperation.PrescribedRow) (longSide : ℝ) (hfit : row.H ≤ longSide)
      (x y : ℝ) (swapped : Bool) (theta : ℝ)
      (htLower : (1 / 3 : ℝ) ≤ theta) (htUpper : theta ≤ (2 / 5 : ℝ)),
      (∀ j < row.demand, N ≤ row.indices j) → (N : ℝ) * row.H ≤ (11 / 10 : ℝ) →
      row.endpoint ≤ (1 + Geometry.eta) * row.H →
      (MainRowOperation.startAndSplit state forbidden row longSide hfit x y swapped theta (by linarith) (by linarith)).JobGeometry →
      ∀ key ∈ MainRowOperation.newJobs state forbidden row longSide hfit x y swapped,
        (N : ℝ) * ((MainRowOperation.startAndSplit state forbidden row longSide hfit x y swapped theta
          (by linarith) (by linarith)).rectangles key).shortSide ≤ (3 / 4 : ℝ) := by
  filter_upwards [eventually_principal_creation_bound] with N hprincipal
  intro state forbidden row longSide hfit x y swapped theta htLower htUpper hindices hparent hendpoint hgeometry key hkey
  have hdimensions := MainRowOperation.startAndSplit_children_dimensions state forbidden row longSide hfit x y swapped
    theta htLower htUpper hendpoint
  have hchildren := endpoint_child_short_bounds row.endpoint theta row.endpoint_positive.le htLower htUpper
  change key ∈ rowNewJobs row (MainRowOperation.childBase state forbidden row longSide hfit x y swapped) at hkey
  rw [mem_rowNewJobs] at hkey
  rcases hkey with ⟨j, rfl⟩ | rfl | rfl
  · have hactive : PieceId.principal (row.indices j) ∈
        (MainRowOperation.startAndSplit state forbidden row longSide hfit x y swapped theta (by linarith) (by linarith)).active := by
      rw [MainRowOperation.startAndSplit_job_mem_iff _ _ _ _ _ _ _ _ _ _ _ _ (by trivial)]
      exact Or.inr ((mem_rowNewJobs row _ _).mpr (Or.inl ⟨j, rfl⟩))
    exact hprincipal (row.indices j) (hindices j j.isLt) _ (hgeometry.principal_gap_profile hactive).2
  · have hd := congrArg Prod.snd hdimensions.1
    dsimp only at hd
    rw [hd]
    exact (endpoint_creation_bound hparent hendpoint hchildren.1).trans (by norm_num)
  · have hd := congrArg Prod.snd hdimensions.2
    dsimp only at hd
    rw [hd]
    exact (endpoint_creation_bound hparent hendpoint hchildren.2).trans (by norm_num)

end

end TailPacking.NewJobScale
