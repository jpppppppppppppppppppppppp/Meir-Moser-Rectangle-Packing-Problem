import ProofFormalization.ActualSourcePositions
import ProofFormalization.RuntimeSourceCost
import ProofFormalization.RuntimeMainRelativeSupport
import ProofFormalization.RuntimeComparisonCache

/-! The actual principal ledger is bounded by the frozen literal source
experiment plus the actual main-query compensation. No future success is
inserted into the query filtration. -/
namespace TailPacking.RuntimePrincipal

open Set MeasureTheory PackingState Scheduling ConstructionRuntime PrincipalLedger
  ActualSourcePool RuntimeMain RuntimeInherited RuntimeObstructions
noncomputable section
set_option maxHeartbeats 800000

def sourcePositions (m N : ℕ) : Finset ℕ :=
  regionPositions m (workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)))

def mainCompensation (m horizon N time : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  queryLoad m horizon N time (sourcePositions m N) sample -
    usedWeight m horizon N time (sourcePositions m N) sample

def frozenOutput (m horizon first N : ℕ) (sample : AdaptiveQueries.Sample) : ℝ :=
  let bins := workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))
  let registry := (run m horizon first sample).physical.registry
  literalOutput registry (sourceKeys registry m bins) m bins N (actualSource registry m bins sample)

def frozenBad (m horizon first N : ℕ) : Set AdaptiveQueries.Sample :=
  {sample |
    let bins := workingBins m ((N : ℝ) ^ (4 / 5 : ℝ))
    let registry := (run m horizon first sample).physical.registry
    actualSource registry m bins sample ∈ literalBad registry (sourceKeys registry m bins) m bins N}

/-- One full-probability event handles every query time, so the eventual
detection argument will not incur a union bound over times. -/
theorem eventually_actual_principal_comparison (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ horizon N : ℕ,
      (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ time first : ℕ,
      first ≤ time →
      (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
      (∀ bin ∈ workingBins m ((N : ℝ) ^ (4 / 5 : ℝ)),
        bin ∈ (run m horizon time sample).cached → (run m horizon time sample).bad bin = none) →
      (run m horizon time sample).physical.registry.principalLoad N ≤
        frozenOutput m horizon first N sample + mainCompensation m horizon N time sample := by
  obtain ⟨b, hb, hmain⟩ := eventually_actual_working_main_ledger_bound a ha haUpper
  obtain ⟨c, _, hsource⟩ := eventually_actual_cached_source_cost a ha haUpper
  obtain ⟨d, _, hliteral⟩ := eventually_actual_cached_cost_bound a ha haUpper
  refine ⟨max b (max c d), hb.trans (le_max_left _ _), ?_⟩
  intro m hm horizon N hS
  have hbm : b ≤ m := (le_max_left _ _).trans hm
  have hcm : c ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hdm : d ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm1 := hb.trans hbm
  have hsmall : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := (by norm_num : (40 : ℝ) ^ 4 ≤ 1000 ^ 4).trans hS
  have hmainAll : ∀ᵐ sample ∂AdaptiveQueries.sampleLaw, ∀ time : ℕ,
      ∃ entries, Trace m (run m horizon time sample).physical entries ∧
        (∀ entry ∈ entries, RowOccurred m horizon time sample entry) ∧
        mainEntriesLoad entries N ≤ queryLoad m horizon N time (sourcePositions m N) sample :=
    ae_all_iff.mpr (fun time => hmain m hbm horizon time N hsmall)
  filter_upwards [hmainAll, hliteral] with sample hentries hcost
  intro time first horder hfreeze hgood
  obtain ⟨entries, trace, hoccurred, hmainLoad⟩ := hentries time
  have hsourceLoad := hsource m hcm horizon time first time sample N le_rfl horder hS hfreeze
    entries trace hoccurred
  have hliteralLoad := hcost m hdm hm1 horizon first time N horder hS hfreeze hgood
  rw [positions_pool] at hliteralLoad
  have hsplit := trace.principalLoad_split N
  change inheritedEntriesLoad entries N + usedWeight m horizon N time (sourcePositions m N) sample ≤
    cachedSourceCost _ m N (sourcePositions m N) _ at hsourceLoad
  change cachedSourceCost _ m N (sourcePositions m N) _ ≤ frozenOutput m horizon first N sample at hliteralLoad
  unfold mainCompensation
  linarith

theorem eventually_reduced_principal_comparison (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧ 1 ≤ N₀ ∧ ∀ m ≥ m₀, ∀ horizon N : ℕ,
      N₀ ≤ N → (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      sample ∈ reducedPrincipal m horizon N → ∀ time first : ℕ,
      first ≤ time → (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
      (run m horizon time sample).physical.registry.principalLoad N ≤
        frozenOutput m horizon first N sample + mainCompensation m horizon N time sample := by
  obtain ⟨b, hb, hcomparison⟩ := eventually_actual_principal_comparison a ha haUpper
  obtain ⟨c, N₀, _, hN₀, hbad⟩ := eventually_reducedPrincipal_working_bad_none
  refine ⟨max b c, N₀, hb.trans (le_max_left _ _), hN₀, ?_⟩
  intro m hm horizon N hN hS
  filter_upwards [hcomparison m ((le_max_left _ _).trans hm) horizon N hS] with sample hs
  intro hsample time first horder hfreeze
  exact hs time first horder hfreeze (fun bin hbin _ =>
    hbad m ((le_max_right _ _).trans hm) horizon N sample hN hsample bin hbin time)

/-- Once the permanent principal ledger is bad, it remains bad. If its one
frozen source experiment is good, every sufficiently late query count detects
the same main compensation deviation. No union bound over query counts occurs. -/
theorem eventually_reduced_main_persistence (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧ 1 ≤ N₀ ∧ ∀ m ≥ m₀, ∀ horizon N : ℕ,
      N₀ ≤ N → (1000 : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      ∀ᵐ sample ∂AdaptiveQueries.sampleLaw,
      sample ∈ reducedPrincipal m horizon N → ∀ first : ℕ,
      (run m horizon first sample).physical.cursor = physicalFreezeIndex m N →
      sample ∉ frozenBad m horizon first N →
      ∃ start : ℕ, ∀ time ≥ start, (1 / 50 : ℝ) ≤ mainCompensation m horizon N time sample := by
  obtain ⟨m₀, N₀, hm₀, hN₀, hcomparison⟩ := eventually_reduced_principal_comparison a ha haUpper
  refine ⟨m₀, N₀, hm₀, hN₀, ?_⟩
  intro m hm horizon N hN hS
  filter_upwards [hcomparison m hm horizon N hN hS] with sample hs
  intro hsample first hfreeze hnotbad
  obtain ⟨badTime, hbadTime⟩ := hsample.1.2.1
  have houtput : frozenOutput m horizon first N sample < (83 / 100 : ℝ) := by
    apply lt_of_not_ge
    intro h
    exact hnotbad (Or.inr h)
  refine ⟨max badTime first, ?_⟩
  intro time htime
  have hbefore : badTime ≤ time := (le_max_left _ _).trans htime
  have hfirst : first ≤ time := (le_max_right _ _).trans htime
  have hpersist := (run_registry_persists m horizon sample hbefore).principalLoad_le N
  have hcompare := hs hsample time first hfirst hfreeze
  linarith

def mainRate : ℝ := (1 / 50 : ℝ) ^ 2 / (256 * ((81 / 100 : ℝ) + (1 / 50 : ℝ) / 3))

theorem mainRate_pos : 0 < mainRate := by norm_num [mainRate]

theorem eventually_main_compensation_tail (a : ℝ) (ha : 0 < a) (haUpper : a ≤ 1 / 5) :
    ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧ 1 ≤ N₀ ∧ ∀ m ≥ m₀, ∀ N ≥ N₀,
      ∀ horizon time : ℕ,
      AdaptiveQueries.sampleLaw.real {sample | (1 / 50 : ℝ) ≤ mainCompensation m horizon N time sample} ≤
        Real.exp (-mainRate * (N : ℝ) ^ (1 / 5 : ℝ)) := by
  obtain ⟨m₀, N₀, hm₀, htail⟩ := eventually_actual_main_compensation a 6 ha haUpper (by norm_num)
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨large, hlarge⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Filter.eventually_ge_atTop ((100 : ℝ) ^ 4)))
  refine ⟨m₀, max 1 (max N₀ large), hm₀, le_max_left _ _, ?_⟩
  intro m hm N hN horizon time
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hL : large ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have ht := htail m hm N hN₀ horizon time (sourcePositions m N)
    (fun index hindex => working_position_bounds m ((N : ℝ) ^ (4 / 5 : ℝ)) (hlarge N hL) index hindex)
    (1 / 50) (by norm_num)
  have heq : {sample | (1 / 50 : ℝ) ≤ mainCompensation m horizon N time sample} =
      {sample | usedWeight m horizon N time (sourcePositions m N) sample + (1 / 50 : ℝ) ≤
        queryLoad m horizon N time (sourcePositions m N) sample} := by
    ext sample
    simp only [Set.mem_setOf_eq, mainCompensation]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact ht

end
end TailPacking.RuntimePrincipal
