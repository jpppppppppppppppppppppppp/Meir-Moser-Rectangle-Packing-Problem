import ProofFormalization.WindowAsymptotics
import ProofFormalization.Geometry

/-!
# Exact inherited jobs as measurable functions

The window, its first integer, its cardinality, the reserved row demand, and
the fractional load are defined with the manuscript's formulas. Values outside
the geometric domain make these functions total; the positive-window lemmas
identify the nonzero denominators on every actual eligible job.
-/

namespace TailPacking.Jobs

open Set MeasureTheory

noncomputable section

theorem measurable_nat_sInf : Measurable (sInf : Set ℕ → ℕ) := by
  classical
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have heq : {s : Set ℕ | sInf s = 0} = {s | 0 ∈ s} ∪ {∅} := by
      ext s
      simp [Nat.sInf_eq_zero, or_comm]
    change MeasurableSet {s : Set ℕ | sInf s = 0}
    rw [heq]
    exact (measurableSet_mem 0).union (measurableSet_singleton ∅)
  | succ n =>
    have heq : {s : Set ℕ | sInf s = n + 1} =
        {s | n + 1 ∈ s} ∩ ⋂ k : ℕ, ⋂ (_ : k < n + 1), {s | k ∉ s} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        have hnonempty := Nat.nonempty_of_sInf_eq_succ h
        constructor
        · simpa only [h] using Nat.sInf_mem hnonempty
        · intro k hk hks
          have hle := Nat.sInf_le hks
          omega
      · rintro ⟨hmem, hminimal⟩
        rw [Nat.sInf_def (show s.Nonempty from ⟨n + 1, hmem⟩)]
        exact (Nat.find_eq_iff _).mpr ⟨hmem, hminimal⟩
    change MeasurableSet {s : Set ℕ | sInf s = n + 1}
    rw [heq]
    exact (measurableSet_mem (n + 1)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_notMem k)

theorem measurable_admissible : Measurable Windows.admissible := by
  apply measurable_set_iff.mpr
  intro n
  apply measurableSet_setOf.mp
  simp only [Windows.admissible, Set.setOf_and]
  exact (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const))

def windowFirst (H : ℝ) : ℕ := sInf (Windows.admissible H)

def windowLength (H : ℝ) : ℕ := (Windows.admissible H).ncard

def maximumWidth (H : ℝ) : ℝ := 1 / (windowFirst H : ℝ)

def endpointReserve (H : ℝ) : ℝ := (1 / 8 : ℝ) * H ^ (5 / 4 : ℝ)

def jobDemand (W H : ℝ) : ℕ := Geometry.rowDemand W (endpointReserve H) (maximumWidth H)

def fractionalLoad (N : ℕ) (W H : ℝ) : ℝ := by
  classical
  exact if N ∈ Windows.admissible H then (jobDemand W H : ℝ) / (windowLength H : ℝ) else 0

theorem measurable_windowFirst : Measurable windowFirst :=
  measurable_nat_sInf.comp measurable_admissible

theorem measurable_windowLength : Measurable windowLength :=
  measurable_ncard.comp measurable_admissible

theorem measurable_maximumWidth : Measurable maximumWidth := by
  unfold maximumWidth
  exact measurable_const.div (Measurable.of_discrete.comp measurable_windowFirst)

theorem measurable_endpointReserve : Measurable endpointReserve := by
  unfold endpointReserve
  fun_prop

theorem measurable_jobDemand : Measurable (fun z : ℝ × ℝ => jobDemand z.1 z.2) := by
  unfold jobDemand Geometry.rowDemand
  apply Measurable.nat_floor
  exact (measurable_fst.sub (measurable_endpointReserve.comp measurable_snd)).div
    (measurable_maximumWidth.comp measurable_snd)

theorem measurable_fractionalLoad (N : ℕ) :
    Measurable (fun z : ℝ × ℝ => fractionalLoad N z.1 z.2) := by
  unfold fractionalLoad
  apply Measurable.ite
  · exact measurableSet_setOf.mpr
      ((measurable_set_mem N).comp (measurable_admissible.comp measurable_snd))
  · exact (Measurable.of_discrete.comp measurable_jobDemand).div
      (Measurable.of_discrete.comp (measurable_windowLength.comp measurable_snd))
  · exact measurable_const

theorem eligible_height_pos {N : ℕ} {H : ℝ} (hN : N ∈ Windows.admissible H) : 0 < H := by
  have hbase : 0 < Windows.windowFunction 1 (N : ℝ) := by
    unfold Windows.windowFunction
    positivity
  exact hbase.trans_le hN.2.1

theorem windowLength_pos_of_eligible {N : ℕ} {H : ℝ} (hN : N ∈ Windows.admissible H) :
    0 < windowLength H := by
  exact (Set.ncard_pos (Windows.admissible_finite (eligible_height_pos hN))).mpr ⟨N, hN⟩

theorem windowFirst_mem_of_eligible {N : ℕ} {H : ℝ} (hN : N ∈ Windows.admissible H) :
    windowFirst H ∈ Windows.admissible H := Nat.sInf_mem ⟨N, hN⟩

theorem maximumWidth_pos_of_eligible {N : ℕ} {H : ℝ} (hN : N ∈ Windows.admissible H) :
    0 < maximumWidth H := by
  have hfirst := (windowFirst_mem_of_eligible hN).1
  have hfirstReal : (0 : ℝ) < windowFirst H := by
    exact_mod_cast (show 0 < windowFirst H by omega)
  unfold maximumWidth
  positivity

theorem fractionalLoad_nonneg (N : ℕ) (W H : ℝ) : 0 ≤ fractionalLoad N W H := by
  unfold fractionalLoad
  split_ifs <;> positivity

end

end TailPacking.Jobs
