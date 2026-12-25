import ProofFormalization.RuntimeComparisonInputs

/-! Good comparison inputs eliminate actual cached bad certificates.
A cached bin is not assumed to be good: cacheBad also inserts cached bins. -/
namespace TailPacking.RuntimeObstructions

open Set Filter PackingState Scheduling ConstructionRuntime

noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] Bins.binStart Bins.binLength

theorem bad_bin_none_of_inputs {origin : ℕ} (ho : 1 ≤ origin)
    (horizon : ℕ) (sample : AdaptiveQueries.Sample) (bin : ℕ)
    (hinputs : ∀ index ∈ LabelLedger.indices origin bin, ∀ time,
      (run origin horizon time sample).physical.registry.principalLoad index ≤ (85 / 100 : ℝ) ∧
        (run origin horizon time sample).physical.registry.endpointLoad index ≤ (1 / 100 : ℝ))
    (hnoBin : sample ∉ anyBin origin horizon) (time : ℕ) :
    (run origin horizon time sample).bad bin = none := by
  cases hbad : (run origin horizon time sample).bad bin with
  | none => rfl
  | some reason =>
    obtain ⟨previous, _, hcert⟩ := run_bad_cached_origin origin horizon time sample bin reason hbad
    rcases hcert.2 with hinput | hoccupancy
    · obtain ⟨index, hi, _, hfail⟩ := inputFailure_some hinput.2.2
      have hwork := run_binWork ho horizon previous sample (Or.inl hinput.1)
      have hgood := hinputs index hi previous
      rw [hwork.2.1] at hfail
      exact (hfail.elim (not_lt_of_ge hgood.1) (not_lt_of_ge hgood.2)).elim
    · have hreason := hoccupancy.2.1
      subst reason
      exact (hnoBin ⟨bin, previous, badCertificate_binOccupancy_actual ho horizon previous sample bin hcert⟩).elim

/-- All indices of the considered bin lie in the concrete source comparison
set. No premise says that being cached implies a successful certificate. -/
theorem eventually_reducedPrincipal_comparison_bad_none :
    ∃ origin₀ target₀ : ℕ, 1 ≤ origin₀ ∧ 1 ≤ target₀ ∧ ∀ origin, origin₀ ≤ origin →
      ∀ horizon target sample, target₀ ≤ target → sample ∈ reducedPrincipal origin horizon target →
        ∀ bin, LabelLedger.indices origin bin ⊆
          ActualSourcePool.comparisonPositions ((target : ℝ) ^ (4 / 5 : ℝ)) → ∀ time,
            (run origin horizon time sample).bad bin = none := by
  obtain ⟨origin₀, target₀, ho, ht, hinputs⟩ := eventually_reducedPrincipal_comparison_inputs
  refine ⟨origin₀, target₀, ho, ht, ?_⟩
  intro origin horigin horizon target sample htarget hs bin hsubset time
  exact bad_bin_none_of_inputs (ho.trans horigin) horizon sample bin
    (fun index hi previous => hinputs origin horigin horizon target sample htarget hs index (hsubset hi) previous)
    (fun hbad => hs.2 (Or.inr hbad)) time

/-- For every actual working bin and every actual query time, the bad cache
is empty on the least-principal event. This includes cached and uncached bins. -/
theorem eventually_reducedPrincipal_working_bad_none :
    ∃ origin₀ target₀ : ℕ, 1 ≤ origin₀ ∧ 1 ≤ target₀ ∧ ∀ origin, origin₀ ≤ origin →
      ∀ horizon target sample, target₀ ≤ target → sample ∈ reducedPrincipal origin horizon target →
        ∀ bin ∈ ActualSourcePool.workingBins origin ((target : ℝ) ^ (4 / 5 : ℝ)), ∀ time,
          (run origin horizon time sample).bad bin = none := by
  obtain ⟨origin₀, target₀, ho, ht, hbad⟩ := eventually_reducedPrincipal_comparison_bad_none
  have hscale := (tendsto_rpow_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨large, hlarge⟩ := eventually_atTop.mp (hscale.eventually_ge_atTop ((100 : ℝ) ^ 4))
  refine ⟨origin₀, max target₀ large, ho, ht.trans (le_max_left _ _), ?_⟩
  intro origin horigin horizon target sample htarget hs bin hbin time
  apply hbad origin horigin horizon target sample ((le_max_left _ _).trans htarget) hs bin _ time
  intro index hi
  apply ActualSourcePool.working_subset_comparison origin ((target : ℝ) ^ (4 / 5 : ℝ))
    (hlarge target ((le_max_right _ _).trans htarget))
  exact Finset.mem_biUnion.mpr ⟨bin, hbin, hi⟩

end
end TailPacking.RuntimeObstructions
