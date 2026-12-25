import ProofFormalization.FixedPoolConcentration

namespace TailPacking.FixedPoolPrincipal

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] MainGroups.groupLoad MainGroups.positionLoad MainGroups.sampledHeight
attribute [local instance] Classical.propDecidable
local instance permutationMeasurableSpace (size : ℕ) : MeasurableSpace (Equiv.Perm (Fin size)) := ⊤
local instance permutationSingletonClass (size : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin size)) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Finset ℕ) := ⊤
local instance : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩

abbrev Source {jobs bins : ℕ} (P : Pool jobs bins) :=
  (Fin jobs → ℝ) × (∀ b, Equiv.Perm (Fin (capacity P b)))

def sourceLaw {jobs bins : ℕ} (P : Pool jobs bins) : Measure (Source P) :=
  (Concentration.uniformMarks jobs).prod (PermutationConcentration.binPermutationLaw (capacity P))

instance sourceLaw_probability {jobs bins : ℕ} (P : Pool jobs bins) : IsProbabilityMeasure (sourceLaw P) := by
  letI := Concentration.uniformMarks_probability jobs
  unfold sourceLaw
  infer_instance

/-- The same source law already extracted from actual unread coordinates. -/
theorem sourceLaw_eq_poolSampling {jobs bins : ℕ} (P : Pool jobs bins) :
    sourceLaw P = PoolSampling.sourceLaw (Fin jobs) (capacity P) := rfl

theorem measurable_actualQuotas {jobs bins : ℕ} (P : Pool jobs bins) :
    Measurable (fun u : Fin jobs → ℝ => fun r b => actualQuota P r b (u r)) := by
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro b
  unfold actualQuota FixedPoolAverages.roundedQuota
  exact (measurable_of_countable Int.toNat).comp
    ((Int.measurable_floor.comp (measurable_const.add (measurable_pi_apply r))).sub
      (Int.measurable_floor.comp (measurable_const.add (measurable_pi_apply r))))

theorem measurableSet_quotaValid {jobs bins : ℕ} (P : Pool jobs bins) :
    MeasurableSet {u | QuotaValid P u} := by
  let A : Set (Fin jobs → Fin bins → ℕ) := {q | ∀ b, (∑ r, q r b) ≤ capacity P b}
  exact A.to_countable.measurableSet.preimage (measurable_actualQuotas P)

theorem measurable_averagedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) :
    Measurable (averagedLoad P N) := by
  unfold averagedLoad FixedPoolAverages.algebraicObservable
  exact measurable_const.add (Finset.measurable_sum _ (fun r _ =>
    (QuotaObservable.measurable_jobObservable _ _ _ _).comp (measurable_pi_apply r)))

/-- Algebraic extensions are defined only to make the whole product-space event measurable.
For valid quotas they are precisely the actual labeled allocation observables. -/
def totalPermutedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (s : Source P) : ℝ :=
  if hv : QuotaValid P s.1 then permutedLoad P N s.1 hv s.2 else 0

def totalInheritedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) (s : Source P) : ℝ :=
  if hv : QuotaValid P s.1 then inheritedLoad P N s.1 hv s.2 else 0

theorem measurable_totalPermutedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) :
    Measurable (totalPermutedLoad P N) := by
  unfold totalPermutedLoad permutedLoad QuotaValid
  let f : (Fin jobs → Fin bins → ℕ) × (∀ b, Equiv.Perm (Fin (capacity P b))) → ℝ := fun x =>
    if hc : ∀ b, (∑ r, x.1 r b) ≤ capacity P b then
      ∑ b, ∑ i, FixedPoolAverages.numberedCost (fun r => x.1 r b) (capacity P b) (hc b)
        (fun r => load P N r b) (weight P N (1 / 1000) b) i (x.2 b i)
    else 0
  have h := (measurable_of_countable f).comp
    (((measurable_actualQuotas P).comp measurable_fst).prodMk measurable_snd)
  convert h using 1
  funext s
  by_cases hv : ∀ b, (∑ r, actualQuota P r b (s.1 r)) ≤ capacity P b <;>
    simp [f, hv]

theorem measurable_totalInheritedLoad {jobs bins : ℕ} (P : Pool jobs bins) (N : ℕ) :
    Measurable (totalInheritedLoad P N) := by
  unfold totalInheritedLoad inheritedLoad inheritedAt QuotaValid
  let f : (Fin jobs → Fin bins → ℕ) × (∀ b, Equiv.Perm (Fin (capacity P b))) → ℝ := fun x =>
    if hc : ∀ b, (∑ r, x.1 r b) ≤ capacity P b then
      ∑ y : Σ b, Fin (capacity P b),
        match BinLabels.owner (fun r => x.1 r y.1) (capacity P y.1) (hc y.1) (x.2 y.1) y.2 with
        | none => 0
        | some r => load P N r y.1 y.2
    else 0
  have h := (measurable_of_countable f).comp
    (((measurable_actualQuotas P).comp measurable_fst).prodMk measurable_snd)
  convert h using 1
  funext s
  by_cases hv : ∀ b, (∑ r, actualQuota P r b (s.1 r)) ≤ capacity P b
  · simp [f, hv]
    rfl
  · simp [f, hv]

/-- Elementary product integration, with the section bound checked at every first coordinate. -/
theorem product_bad_probability {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (bad : Set (A × B)) (hbad : MeasurableSet bad) {ε : ℝ} (hε : 0 ≤ ε)
    (hsection : ∀ a, ν.real {b | (a, b) ∈ bad} ≤ ε) : (μ.prod ν).real bad ≤ ε := by
  have hm : (μ.prod ν) bad ≤ ENNReal.ofReal ε := by
    rw [Measure.prod_apply hbad]
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal ε ∂μ := by
        apply lintegral_mono
        intro a
        change ν {b | (a, b) ∈ bad} ≤ ENNReal.ofReal ε
        rw [← ofReal_measureReal (μ := ν) (s := {b | (a, b) ∈ bad})]
        exact ENNReal.ofReal_le_ofReal (hsection a)
      _ = _ := by simp
  calc
    (μ.prod ν).real bad ≤ (ENNReal.ofReal ε).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    _ = ε := ENNReal.toReal_ofReal hε

/-- Adaptive main groups may depend on the whole already sampled source pool. -/
structure GroupFamily {jobs bins : ℕ} (P : Pool jobs bins) (Ω : Type) (full : MeasurableSpace Ω) where
  time : ℕ
  filtration : Source P → Filtration ℕ full
  members : Source P → ℕ → Ω → Finset ℕ
  reference : Source P → ℕ → Ω → ℝ
  mark : Source P → ℕ → Ω → ℝ
  members_measurable : ∀ j, Measurable (fun x : Source P × Ω => members x.1 j x.2)
  reference_measurable : ∀ j, Measurable (fun x : Source P × Ω => reference x.1 j x.2)
  mark_measurable : ∀ j, Measurable (fun x : Source P × Ω => mark x.1 j x.2)

/-- All assumptions here describe the adapted geometry and fresh marks, not their means or tails. -/
structure FreshGroups {jobs bins : ℕ} {P : Pool jobs bins} {Ω : Type} {full : MeasurableSpace Ω}
    (G : GroupFamily P Ω full) (prob : Measure Ω) (N : ℕ) (Z₀ : ℝ) : Prop where
  members_past : ∀ s, QuotaValid P s.1 → ∀ j < G.time,
    Measurable[G.filtration s j] (G.members s j)
  reference_past : ∀ s, QuotaValid P s.1 → ∀ j < G.time,
    Measurable[G.filtration s j] (G.reference s j)
  mark_adapted : ∀ s, QuotaValid P s.1 → ∀ j < G.time,
    Measurable[G.filtration s (j + 1)] (G.mark s j)
  mark_fresh : ∀ s, QuotaValid P s.1 → ∀ j < G.time,
    Indep (G.filtration s j) ((borel ℝ).comap (G.mark s j)) prob
  mark_law : ∀ s, QuotaValid P s.1 → ∀ j < G.time, prob.map (G.mark s j) = MainGroups.unitLaw
  geometry : ∀ s, QuotaValid P s.1 → ∀ j < G.time, ∀ ω,
    Z₀ ≤ G.reference s j ω ∧ (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) ≤ G.reference s j ω ∧
    G.reference s j ω ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) ∧
    ∀ i ∈ G.members s j ω, 1 ≤ i ∧ G.reference s j ω ≤ (i : ℝ)
  subset_main : ∀ s, ∀ hv : QuotaValid P s.1, ∀ ω, ∀ j < G.time,
    G.members s j ω ⊆ mainPositions P s.1 hv s.2
  disjoint : ∀ s, QuotaValid P s.1 → ∀ ω,
    (↑(Finset.range G.time) : Set ℕ).PairwiseDisjoint (fun j => G.members s j ω)

def actualPrincipal {jobs bins : ℕ} {P : Pool jobs bins} {Ω : Type} {full : MeasurableSpace Ω}
    (G : GroupFamily P Ω full) (N : ℕ) (x : Source P × Ω) : ℝ :=
  totalInheritedLoad P N x.1 + ∑ j ∈ Finset.range G.time,
    MainGroups.groupLoad N (G.members x.1 j x.2) (G.reference x.1 j x.2) (G.mark x.1 j x.2)

theorem measurable_actualPrincipal {jobs bins : ℕ} {P : Pool jobs bins} {Ω : Type}
    {full : MeasurableSpace Ω} (G : GroupFamily P Ω full) (N : ℕ) :
    Measurable (actualPrincipal G N) := by
  unfold actualPrincipal
  exact ((measurable_totalInheritedLoad P N).comp measurable_fst).add
    (Finset.measurable_sum _ (fun j _ => (MainGroups.measurable_groupLoad_joint N).comp
      ((G.members_measurable j).prodMk ((G.reference_measurable j).prodMk (G.mark_measurable j)))))


/-- The explicit rate after fixing all three deviations to one hundredth. -/
def principalRate : ℝ := 1 / 384000000

theorem principalRate_pos : 0 < principalRate := by norm_num [principalRate]

/-- Full fixed-pool principal estimate on genuine source and fresh-group randomness.
The event includes valid actual allocations; bin-capacity failures are separate bad events. -/
theorem eventually_valid_fixed_pool_principal_tail (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∃ S₀ Z₀ : ℝ, ∀ N ≥ N₀, ∀ jobs bins : ℕ, ∀ P : Pool jobs bins,
      ∀ C : ℝ, Valid P N S₀ C K → ∀ {Ω : Type} {full : MeasurableSpace Ω},
      ∀ (prob : Measure Ω) [IsProbabilityMeasure prob] (G : GroupFamily P Ω full),
      FreshGroups G prob N Z₀ →
      ((sourceLaw P).prod prob).real {x | QuotaValid P x.1.1 ∧ (85 / 100 : ℝ) ≤ actualPrincipal G N x} ≤
        3 * Real.exp (-principalRate * (N : ℝ) ^ (7 / 50 : ℝ)) := by
  obtain ⟨N₁, S₀, hquota⟩ := eventually_actual_quota_tail K hK
  obtain ⟨N₂, hperm⟩ := eventually_actual_permutation_tail K
  obtain ⟨N₃, Z₀, hmain⟩ := eventually_actual_main_group_tail K hK
  refine ⟨max 1 (max N₁ (max N₂ N₃)), S₀, Z₀, ?_⟩
  intro N hN jobs bins P C hP Ω full prob hprob G hG
  have hn1 : 1 ≤ N := by omega
  have hnreal : (1 : ℝ) ≤ N := by exact_mod_cast hn1
  have hn₁ : N₁ ≤ N := by omega
  have hn₂ : N₂ ≤ N := by omega
  have hn₃ : N₃ ≤ N := by omega
  letI := Concentration.uniformMarks_probability jobs
  let μ := Concentration.uniformMarks jobs
  let ν := PermutationConcentration.binPermutationLaw (capacity P)
  let error := Real.exp (-principalRate * (N : ℝ) ^ (7 / 50 : ℝ))
  have herr : 0 ≤ error := Real.exp_nonneg _
  let E₁ : Set (Fin jobs → ℝ) := {u | (82 / 100 : ℝ) ≤ averagedLoad P N u}
  let E₂ : Set (Source P) := {s | QuotaValid P s.1 ∧
    averagedLoad P N s.1 + (1 / 100 : ℝ) ≤ totalPermutedLoad P N s}
  let E₃ : Set (Source P × Ω) := {x | QuotaValid P x.1.1 ∧
    totalPermutedLoad P N x.1 + (1 / 100 : ℝ) ≤ actualPrincipal G N x}
  have hE₂ : MeasurableSet E₂ :=
    ((measurableSet_quotaValid P).preimage measurable_fst).inter
      (measurableSet_le (((measurable_averagedLoad P N).comp measurable_fst).add measurable_const)
        (measurable_totalPermutedLoad P N))
  have hE₃ : MeasurableSet E₃ :=
    ((measurableSet_quotaValid P).preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (((measurable_totalPermutedLoad P N).comp measurable_fst).add measurable_const)
        (measurable_actualPrincipal G N))
  have hfirst : μ.real E₁ ≤ error := by
    have h := hquota N hn₁ jobs bins P C hP (1 / 100) (by norm_num)
    norm_num only [show (81 / 100 : ℝ) + 1 / 100 = 82 / 100 by norm_num,
      show ((1 / 100 : ℝ) ^ 2 / 38400) = principalRate by norm_num [principalRate]] at h
    convert h using 1
    norm_num [μ, E₁, error, principalRate]
  have hsecond : (sourceLaw P).real E₂ ≤ error := by
    apply product_bad_probability μ ν E₂ hE₂ herr
    intro marks
    by_cases hv : QuotaValid P marks
    · have ht := hperm N hn₂ jobs bins P hP.narrow_envelope marks hv (1 / 100) (by norm_num)
      have he : {p | (marks, p) ∈ E₂} =
          {p | averagedLoad P N marks + (1 / 100 : ℝ) ≤ permutedLoad P N marks hv p} := by
        ext p
        simp [E₂, totalPermutedLoad, hv]
      rw [he]
      apply ht.trans
      apply Real.exp_le_exp.mpr
      have hp := Real.rpow_le_rpow_of_exponent_le hnreal
        (by norm_num : (7 / 50 : ℝ) ≤ 3 / 10)
      have hh := mul_le_mul (show principalRate ≤ (1 / 100 : ℝ) ^ 2 / 9600 by norm_num [principalRate])
        hp (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by norm_num : 0 ≤ (1 / 100 : ℝ) ^ 2 / 9600)
      simpa only [neg_mul] using neg_le_neg hh
    · have he : {p | (marks, p) ∈ E₂} = ∅ := by ext p; simp [E₂, hv]
      rw [he]
      simpa using herr
  have hthird : ((sourceLaw P).prod prob).real E₃ ≤ error := by
    apply product_bad_probability (sourceLaw P) prob E₃ hE₃ herr
    intro s
    by_cases hv : QuotaValid P s.1
    · have ht := hmain N hn₃ jobs bins P hP.narrow_envelope s.1 hv s.2 prob
        (G.filtration s) (G.members s) (G.reference s) (G.mark s) G.time (1 / 100) (by norm_num)
        (hG.members_past s hv) (hG.reference_past s hv) (hG.mark_adapted s hv)
        (hG.mark_fresh s hv) (hG.mark_law s hv) (hG.geometry s hv)
        (hG.subset_main s hv) (hG.disjoint s hv)
      have he : {ω | (s, ω) ∈ E₃} =
          {ω | permutedLoad P N s.1 hv s.2 + (1 / 100 : ℝ) ≤
            inheritedLoad P N s.1 hv s.2 + ∑ j ∈ Finset.range G.time,
              MainGroups.groupLoad N (G.members s j ω) (G.reference s j ω) (G.mark s j ω)} := by
        ext ω
        simp [E₃, actualPrincipal, totalInheritedLoad, totalPermutedLoad, hv]
      rw [he]
      apply ht.trans
      apply Real.exp_le_exp.mpr
      have hp := Real.rpow_le_rpow_of_exponent_le hnreal
        (by norm_num : (7 / 50 : ℝ) ≤ 1 / 5)
      have hh := mul_le_mul
        (show principalRate ≤ (1 / 100 : ℝ) ^ 2 / (256 * ((81 / 100 : ℝ) + (1 / 100 : ℝ) / 3)) by
          norm_num [principalRate]) hp (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by norm_num)
      simpa only [neg_mul] using neg_le_neg hh
    · have he : {ω | (s, ω) ∈ E₃} = ∅ := by ext ω; simp [E₃, hv]
      rw [he]
      simpa using herr
  have hfirstJoint : ((sourceLaw P).prod prob).real ((E₁ ×ˢ (univ : Set (∀ b,
      Equiv.Perm (Fin (capacity P b))))) ×ˢ (univ : Set Ω)) ≤ error := by
    simpa only [sourceLaw, measureReal_prod_prod, probReal_univ, mul_one] using hfirst
  have hsecondJoint : ((sourceLaw P).prod prob).real (E₂ ×ˢ (univ : Set Ω)) ≤ error := by
    simpa only [measureReal_prod_prod, probReal_univ, mul_one] using hsecond
  have hsub : {x | QuotaValid P x.1.1 ∧ (85 / 100 : ℝ) ≤ actualPrincipal G N x} ⊆
      ((E₁ ×ˢ (univ : Set (∀ b, Equiv.Perm (Fin (capacity P b))))) ×ˢ (univ : Set Ω)) ∪
        (E₂ ×ˢ (univ : Set Ω)) ∪ E₃ := by
    intro x hx
    have h := three_layer_bad_inclusion (fun x : Source P × Ω => averagedLoad P N x.1.1)
      (fun x => totalPermutedLoad P N x.1) (actualPrincipal G N) hx.2
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl ⟨⟨h, mem_univ _⟩, mem_univ _⟩)
    · exact Or.inl (Or.inr ⟨⟨hx.1, h⟩, mem_univ _⟩)
    · exact Or.inr ⟨hx.1, h⟩
  have hm := measureReal_mono (μ := (sourceLaw P).prod prob) hsub
  have hu₁ := measureReal_union_le (μ := (sourceLaw P).prod prob)
    ((E₁ ×ˢ (univ : Set (∀ b, Equiv.Perm (Fin (capacity P b))))) ×ˢ (univ : Set Ω))
    (E₂ ×ˢ (univ : Set Ω))
  have hu₂ := measureReal_union_le (μ := (sourceLaw P).prod prob)
    (((E₁ ×ˢ (univ : Set (∀ b, Equiv.Perm (Fin (capacity P b))))) ×ˢ (univ : Set Ω)) ∪
      (E₂ ×ˢ (univ : Set Ω))) E₃
  change _ ≤ 3 * error
  linarith

end
end TailPacking.FixedPoolPrincipal
