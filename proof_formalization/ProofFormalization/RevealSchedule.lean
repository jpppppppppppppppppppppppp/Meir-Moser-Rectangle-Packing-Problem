import ProofFormalization.CausalBounds
import ProofFormalization.LabelLedger

/-!
# The finite queue of whole bins due at a physical cursor

The queue is computed from the actual floor revelation times and the actual
recursive bin starts. The truncation used to compute it loses no due bin.
Creation precedes revelation, and revelation precedes physical eligibility.
-/

namespace TailPacking.RevealSchedule

open Set CausalBounds

noncomputable section

def dueBins (m N : ℕ) : Finset ℕ :=
  (Finset.range (2 * N + 2)).filter (fun b => revealTime (Bins.binStart m b) ≤ N)

theorem due_bin_bound {m N b : ℕ} (hm : 1 ≤ m)
    (h : revealTime (Bins.binStart m b) ≤ N) : b < 2 * N + 2 := by
  have hfloor := Nat.lt_floor_add_one ((9 / 10 : ℝ) * Bins.binStart m b)
  have hN : (revealTime (Bins.binStart m b) : ℝ) ≤ N := by exact_mod_cast h
  have hstart : (b : ℝ) ≤ Bins.binStart m b := by
    exact_mod_cast (show b ≤ Bins.binStart m b by have := Bins.binStart_lower m hm b; omega)
  have hlt : (b : ℝ) < 2 * N + 2 := by
    change (9 / 10 : ℝ) * Bins.binStart m b < (revealTime (Bins.binStart m b) : ℝ) + 1 at hfloor
    nlinarith [Nat.cast_nonneg N (α := ℝ)]
  exact_mod_cast hlt

theorem mem_dueBins {m N b : ℕ} (hm : 1 ≤ m) :
    b ∈ dueBins m N ↔ revealTime (Bins.binStart m b) ≤ N := by
  simp only [dueBins, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨due_bin_bound hm h, h⟩⟩

theorem dueBins_mono {m N M : ℕ} (hm : 1 ≤ m) (hNM : N ≤ M) :
    dueBins m N ⊆ dueBins m M := by
  intro b hb
  exact (mem_dueBins hm).mpr (((mem_dueBins hm).mp hb).trans hNM)

theorem revealTime_mono : Monotone revealTime := by
  intro a b hab
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (by norm_num)

theorem dueBins_downward_closed {m N b a : ℕ} (hm : 1 ≤ m)
    (hb : b ∈ dueBins m N) (hab : a ≤ b) : a ∈ dueBins m N := by
  apply (mem_dueBins hm).mpr
  exact (revealTime_mono ((Bins.binStart_strictMono m hm).monotone hab)).trans
    ((mem_dueBins hm).mp hb)

theorem dueBins_card_bound (m N : ℕ) : (dueBins m N).card ≤ 2 * N + 2 := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- The next action is the least due bin whose certificate has not been cached. -/
def nextDue (m N : ℕ) (cached : Finset ℕ) : Option ℕ :=
  if h : (dueBins m N \ cached).Nonempty then
      some ((dueBins m N \ cached).min' h) else none

theorem nextDue_none_iff (m N : ℕ) (cached : Finset ℕ) :
    nextDue m N cached = none ↔ dueBins m N ⊆ cached := by
  classical
  simp only [nextDue]
  split_ifs with h
  · constructor
    · intro hfalse
      cases hfalse
    · intro hsubset
      obtain ⟨b, hb⟩ := h
      exact False.elim ((Finset.mem_sdiff.mp hb).2 (hsubset (Finset.mem_sdiff.mp hb).1))
  · simp only [true_iff]
    intro b hb
    by_contra hnot
    exact h ⟨b, Finset.mem_sdiff.mpr ⟨hb, hnot⟩⟩

theorem nextDue_some_spec {m N b : ℕ} {cached : Finset ℕ}
    (h : nextDue m N cached = some b) :
    b ∈ dueBins m N ∧ b ∉ cached ∧
      ∀ c ∈ dueBins m N, c ∉ cached → b ≤ c := by
  classical
  unfold nextDue at h
  split_ifs at h with hne
  · have heq := Option.some.inj h
    have hmem := (dueBins m N \ cached).min'_mem hne
    rw [heq] at hmem
    refine ⟨(Finset.mem_sdiff.mp hmem).1, (Finset.mem_sdiff.mp hmem).2, ?_⟩
    intro c hc hnot
    rw [← heq]
    exact Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hc, hnot⟩)

/-- Each completed certificate strictly decreases the number of pending
bins, including a bad certificate that leaves the geometric labels unchanged. -/
theorem caching_next_decreases {m N b : ℕ} {cached : Finset ℕ}
    (h : nextDue m N cached = some b) :
    (dueBins m N \ insert b cached).card < (dueBins m N \ cached).card := by
  classical
  have hs := nextDue_some_spec h
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro i hi
    have hi' := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hi'.1, fun hc => hi'.2 (Finset.mem_insert_of_mem hc)⟩
  · intro heq
    have hb : b ∈ dueBins m N \ cached := Finset.mem_sdiff.mpr ⟨hs.1, hs.2.1⟩
    rw [← heq] at hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_self _ _)

theorem eventually_complete_bins_due_before_members :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m N : ℕ, 1 ≤ m → N₀ ≤ N → ∀ H : ℝ,
      H ≤ 1 / (40 : ℝ) ^ 4 → N ∈ Windows.admissible H →
      ∀ b ∈ Bins.completeBins m H, b ∈ dueBins m (N - 1) := by
  obtain ⟨N₀, hN₀, htime⟩ := eventually_window_revelation_before_members
  refine ⟨N₀, hN₀, ?_⟩
  intro m N hm hN H hsmall hNH b hb
  have hfinite := Windows.admissible_finite (Jobs.eligible_height_pos hNH)
  have hbH := Bins.complete_bin_start_in_window m hm H ⟨N, hNH⟩ hfinite b hb
  have hlt := htime N hN H hsmall hNH (Bins.binStart m b) hbH
  exact (mem_dueBins hm).mpr (by omega)

/-- A newly created job cannot affect a previously cached whole bin. The
creation bound is checked at an actual intersection index of that bin. -/
theorem eventually_new_job_misses_due_bins :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m N b : ℕ, m₀ ≤ m → b ∈ dueBins m N →
      ∀ i creation : ℕ, N ≤ creation → i ∈ LabelLedger.indices m b →
        ¬ ((creation : ℝ) ≤ (3 / 4 : ℝ) * i) := by
  obtain ⟨m₀, hm₀, htime⟩ := eventually_bin_pool_created_before_revelation
  refine ⟨m₀, hm₀, ?_⟩
  intro m N b hm hb i creation hcreation hi hearly
  have hm1 : 1 ≤ m := hm₀.trans hm
  have hstart : m₀ ≤ Bins.binStart m b := hm.trans (by have := Bins.binStart_lower m hm1 b; omega)
  have hi' := (Finset.mem_Ico.mp hi).2
  rw [Bins.binStart] at hi'
  have hlt := htime (Bins.binStart m b) hstart i creation hi' hearly
  have hdue := (mem_dueBins hm1).mp hb
  omega

/-- At the initial cursor every due pool is empty: no job created at or
after the initial cursor can have an eligible member in such a bin. -/
theorem eventually_initial_due_pools_empty :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ b ∈ dueBins m m,
      ∀ creation : ℕ, m ≤ creation → ∀ H : ℝ,
        (∀ i ∈ Windows.admissible H, (creation : ℝ) ≤ (3 / 4 : ℝ) * i) →
        Disjoint (↑(LabelLedger.indices m b) : Set ℕ) (Windows.admissible H) := by
  obtain ⟨m₀, hm₀, hmiss⟩ := eventually_new_job_misses_due_bins
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm b hb creation hc H hearly
  apply Set.disjoint_left.mpr
  intro i hi hH
  exact hmiss m m b hm hb i creation hc hi (hearly i hH)

/-- Both bins inspected by a greedy main row have already reached their
whole-bin revelation times. -/
theorem eventually_main_lookahead_due :
    ∃ S₀ : ℕ, 1 ≤ S₀ ∧ ∀ m S b : ℕ, 1 ≤ m → S₀ ≤ S →
      Bins.binStart m b ≤ S → b ∈ dueBins m (S - 1) ∧ b + 1 ∈ dueBins m (S - 1) := by
  obtain ⟨S₀, hS₀, hsmall⟩ := eventually_sublinear_with_rounding
    (9 / 10 : ℝ) (13 / 20 : ℝ) (by norm_num) (epsilon := 1 / 10) (by norm_num)
  refine ⟨S₀, hS₀, ?_⟩
  intro m S b hm hS hstart
  have hS1 := hS₀.trans hS
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hspan := MainRows.next_bin_start_bound hstart
  have hfloor := Nat.floor_le (show (0 : ℝ) ≤ (9 / 10 : ℝ) * Bins.binStart m (b + 1) by positivity)
  have hsmall' := hsmall S hS
  have hlt : (revealTime (Bins.binStart m (b + 1)) : ℝ) < S := by
    change (revealTime (Bins.binStart m (b + 1)) : ℝ) ≤ _ at hfloor
    nlinarith
  have hltNat : revealTime (Bins.binStart m (b + 1)) < S := by exact_mod_cast hlt
  have hnext : b + 1 ∈ dueBins m (S - 1) := (mem_dueBins hm).mpr (by omega)
  exact ⟨dueBins_downward_closed hm hnext (by omega), hnext⟩

end

end TailPacking.RevealSchedule
