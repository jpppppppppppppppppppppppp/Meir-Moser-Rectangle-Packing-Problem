import ProofFormalization.RuntimeBinCertificates
import ProofFormalization.RuntimeFinitePacking
import ProofFormalization.RuntimeEndpointProbability

/-! Actual bad events indexed by the tested position, not certificate-use time. -/
namespace TailPacking.RuntimeObstructions

open Set MeasureTheory ProbabilityTheory PackingState Scheduling ConstructionRuntime

noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] Bins.binStart Bins.binLength

def principalEvent (origin horizon index : ℕ) : Set AdaptiveQueries.Sample :=
  {sample | ∃ time, (85 / 100 : ℝ) < (run origin horizon time sample).physical.registry.principalLoad index}

def endpointEvent (origin horizon index : ℕ) : Set AdaptiveQueries.Sample :=
  {sample | ∃ time, (1 / 100 : ℝ) ≤ (run origin horizon time sample).physical.registry.endpointLoad index}

def binEvent (origin horizon bin : ℕ) : Set AdaptiveQueries.Sample :=
  {sample | ∃ time,
    CausalBounds.revealTime (Bins.binStart origin bin) ≤ (run origin horizon time sample).physical.cursor ∧
    inputFailure (run origin horizon time sample).physical.registry origin bin = none ∧
    (9 / 10 : ℝ) * Bins.binLength (Bins.binStart origin bin) ≤
      (BinRevelation.occupancy (run origin horizon time sample).physical.registry origin bin
        (sampleQuotaMark sample) : ℝ)}

def anyEndpoint (origin horizon : ℕ) : Set AdaptiveQueries.Sample :=
  {sample | ∃ index, origin ≤ index ∧ sample ∈ endpointEvent origin horizon index}

def anyBin (origin horizon : ℕ) : Set AdaptiveQueries.Sample :=
  {sample | ∃ bin, sample ∈ binEvent origin horizon bin}

/-- Only a least *tested index* is selected. Internal query order and the
physical position at which a cached certificate is later used are irrelevant. -/
def leastPrincipal (origin horizon index : ℕ) : Set AdaptiveQueries.Sample :=
  {sample | origin ≤ index ∧ sample ∈ principalEvent origin horizon index ∧
    ∀ earlier, origin ≤ earlier → earlier < index → sample ∉ principalEvent origin horizon earlier}

def reducedPrincipal (origin horizon index : ℕ) : Set AdaptiveQueries.Sample :=
  leastPrincipal origin horizon index \ (anyEndpoint origin horizon ∪ anyBin origin horizon)

def anyObstruction (origin horizon : ℕ) : Set AdaptiveQueries.Sample :=
  {sample | (∃ index, origin ≤ index ∧ sample ∈ principalEvent origin horizon index) ∨
    sample ∈ anyEndpoint origin horizon ∨ sample ∈ anyBin origin horizon}

theorem anyObstruction_subset_union (origin horizon : ℕ) :
    anyObstruction origin horizon ⊆ anyEndpoint origin horizon ∪ anyBin origin horizon ∪
      ⋃ index, reducedPrincipal origin horizon index := by
  classical
  intro sample hs
  by_cases he : sample ∈ anyEndpoint origin horizon
  · exact Or.inl (Or.inl he)
  by_cases hb : sample ∈ anyBin origin horizon
  · exact Or.inl (Or.inr hb)
  have hp : ∃ index, origin ≤ index ∧ sample ∈ principalEvent origin horizon index := by
    rcases hs with hp | he' | hb'
    · exact hp
    · exact (he he').elim
    · exact (hb hb').elim
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨Nat.find hp, ⟨(Nat.find_spec hp).1, (Nat.find_spec hp).2, ?_⟩, ?_⟩
  · intro earlier horigin hlt hbad
    exact Nat.find_min hp hlt ⟨horigin, hbad⟩
  · exact fun h => h.elim he hb

theorem load_below_origin_zero {origin : ℕ} (horizon time : ℕ)
    (sample : AdaptiveQueries.Sample)
    (hearly : (run origin horizon time sample).physical.registry.CreationEarly)
    {index : ℕ} (hi : index < origin) :
    (run origin horizon time sample).physical.registry.principalLoad index = 0 ∧
      (run origin horizon time sample).physical.registry.endpointLoad index = 0 := by
  classical
  have hzero (key : PieceId) (hk : key ∈ (run origin horizon time sample).physical.registry.registered) :
      Jobs.fractionalLoad index ((run origin horizon time sample).physical.registry.records key).width
        ((run origin horizon time sample).physical.registry.records key).height = 0 := by
    have houtside : index ∉ Windows.admissible ((run origin horizon time sample).physical.registry.records key).height := by
      intro hmem
      have hb := hearly key hk index hmem
      have hl := run_registered_created_lower origin horizon time sample key hk
      have hr : (origin : ℝ) ≤ ((run origin horizon time sample).physical.registry.records key).created := by exact_mod_cast hl
      have hiReal : (index : ℝ) < origin := by exact_mod_cast hi
      have hn : (0 : ℝ) ≤ index := Nat.cast_nonneg index
      linarith
    simp only [Jobs.fractionalLoad, if_neg houtside]
  constructor
  · unfold Registry.principalLoad
    apply Finset.sum_eq_zero
    intro key hk
    cases key <;> simp only
    all_goals first | rfl | exact hzero _ hk
  · unfold Registry.endpointLoad
    apply Finset.sum_eq_zero
    intro key hk
    cases key <;> simp only
    all_goals first | rfl | exact hzero _ hk

/-- Every actual failure origin gives one of the numerical events with its
correct original index or bin. This is entirely deterministic. -/
theorem failureOrigin_mem_anyObstruction {origin : ℕ} (ho : 1 ≤ origin)
    (horizon time : ℕ) (sample : AdaptiveQueries.Sample) (reason : Failure)
    (h : FailureOrigin origin (run origin horizon time sample) reason) :
    sample ∈ anyObstruction origin horizon := by
  rcases h with hload | ⟨bin, hcert⟩
  · have hcursor := (run_cursor_bounds origin horizon time sample).1
    rcases hload.2 with ⟨_, hp⟩ | ⟨_, he⟩
    · exact Or.inl ⟨_, hcursor, time, hp⟩
    · exact Or.inr (Or.inl ⟨_, hcursor, time, he.le⟩)
  · rcases hcert.2 with hinput | hoccupancy
    · obtain ⟨index, hi, _, hload⟩ := inputFailure_some hinput.2.2
      have hindex : origin ≤ index := by
        have hb := Bins.binStart_lower origin ho bin
        have hib := (Finset.mem_Ico.mp hi).1
        change Bins.binStart origin bin ≤ index at hib
        omega
      have hwork := run_binWork ho horizon time sample (Or.inl hinput.1)
      rcases hload with hp | he
      · exact Or.inl ⟨index, hindex, time, by simpa only [hwork.2.1] using hp⟩
      · exact Or.inr (Or.inl ⟨index, hindex, time, by simpa only [hwork.2.1] using he.le⟩)
    · have hreason := hoccupancy.2.1
      subst reason
      exact Or.inr (Or.inr ⟨bin, time, badCertificate_binOccupancy_actual ho horizon time sample bin hcert⟩)

theorem no_origin_of_not_anyObstruction {origin : ℕ} (ho : 1 ≤ origin)
    (horizon : ℕ) (sample : AdaptiveQueries.Sample) (hsafe : sample ∉ anyObstruction origin horizon) :
    ∀ time reason, ¬ FailureOrigin origin (run origin horizon time sample) reason :=
  fun time reason h => hsafe (failureOrigin_mem_anyObstruction ho horizon time sample reason h)

/-- The least-index event supplies every strictly earlier numerical input,
including indices below the initial cursor, where the actual load is zero. -/
theorem eventually_reducedPrincipal_earlier_inputs :
    ∃ origin₀ : ℕ, 1 ≤ origin₀ ∧ ∀ origin, origin₀ ≤ origin → ∀ horizon index sample,
      sample ∈ reducedPrincipal origin horizon index → ∀ earlier, earlier < index → ∀ time,
        (run origin horizon time sample).physical.registry.principalLoad earlier ≤ (85 / 100 : ℝ) ∧
          (run origin horizon time sample).physical.registry.endpointLoad earlier ≤ (1 / 100 : ℝ) := by
  obtain ⟨origin₀, ho, hgeometry⟩ := RuntimeGeometry.eventually_run_invariant (1 / 10) (by norm_num) (by norm_num)
  refine ⟨origin₀, ho, ?_⟩
  intro origin horigin horizon index sample hs earlier hlt time
  by_cases hbefore : earlier < origin
  · obtain ⟨invariant⟩ := hgeometry origin horigin horizon time sample
    have hz := load_below_origin_zero horizon time sample invariant.frame.creation_early hbefore
    rw [hz.1, hz.2]
    norm_num
  · have hge : origin ≤ earlier := Nat.le_of_not_gt hbefore
    constructor
    · exact le_of_not_gt (fun hbad => hs.1.2.2 earlier hge hlt ⟨time, hbad⟩)
    · apply le_of_not_gt
      intro hbad
      exact hs.2 (Or.inl ⟨earlier, hge, time, hbad.le⟩)

end
end TailPacking.RuntimeObstructions
