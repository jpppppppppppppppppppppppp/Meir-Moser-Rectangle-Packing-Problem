import ProofFormalization.RuntimeRegistrationTime

/-! The natural-job width bound persists in records after activation. -/

namespace TailPacking.Scheduling.Registry

open PackingState

noncomputable section

def NaturalWidths (registry : Registry) : Prop :=
  ∀ key ∈ registry.registered, (registry.records key).width ≤
    16 * (registry.records key).height ^ (4 / 5 : ℝ)

theorem empty_naturalWidths (m : ℕ) : (empty m).NaturalWidths := by
  intro key hkey
  simp [empty] at hkey

theorem NaturalWidths.of_persists {before after : Registry} (h : before.NaturalWidths)
    (hpersist : Persists before after) (hnoNew : after.registered ⊆ before.registered) : after.NaturalWidths := by
  intro key hkey
  have hs := hpersist.2 key (hnoNew hkey)
  rw [hs.1, hs.2.1]
  exact h key (hnoNew hkey)

theorem NaturalWidths.assign {registry : Registry} (h : registry.NaturalWidths) (key : PieceId)
    (indices : Finset ℕ) : (registry.assign key indices).NaturalWidths :=
  h.of_persists (assign_persists registry key indices) (Finset.Subset.refl _)

theorem NaturalWidths.activate {registry : Registry} (h : registry.NaturalWidths) (key : PieceId) :
    (registry.activate key).NaturalWidths :=
  h.of_persists (activate_persists registry key) (Finset.Subset.refl _)

theorem NaturalWidths.registerGeometry {registry : Registry} (h : registry.NaturalWidths)
    (geometry : State) (created : ℕ) (hgeometry : geometry.JobGeometry) :
    (registry.registerGeometry geometry created).NaturalWidths := by
  intro key hkey
  by_cases hold : key ∈ registry.registered
  · rw [registerGeometry_old_record registry geometry created key hold]
    exact h key hold
  · have hnew : key ∈ registry.newGeometryKeys geometry := (Finset.mem_union.mp hkey).resolve_left hold
    have hs := (mem_newGeometryKeys registry geometry key).mp hnew
    change ((registry.extend _ _).records key).width ≤ 16 * ((registry.extend _ _).records key).height ^ _
    rw [extend_new_record registry _ _ hnew]
    exact (hgeometry.naturalJobs key hs.1 hs.2.1).2

end

end TailPacking.Scheduling.Registry

namespace TailPacking.ConstructionRuntime

open PackingState Scheduling

noncomputable section

theorem finishSplit_naturalWidths (runtime : State) (mark : ℝ)
    (h : runtime.physical.registry.NaturalWidths)
    (hgeometry : (finishSplit runtime mark).physical.geometry.JobGeometry) :
    (finishSplit runtime mark).physical.registry.NaturalWidths := by
  cases hrow : runtime.row with
  | none => simpa only [finishSplit, hrow, fail] using h
  | some row =>
    cases hparent : runtime.parent with
    | some parent =>
      simp only [finishSplit, hrow, hparent, Physical.State.commitInherited] at hgeometry ⊢
      exact (h.activate parent).registerGeometry _ _ hgeometry
    | none =>
      by_cases hfit : row.H ≤ (runtime.physical.geometry.rectangles .primary).longSide
      · simp only [finishSplit, hrow, hparent, dif_pos hfit, Physical.State.commitMain] at hgeometry ⊢
        exact h.registerGeometry _ _ hgeometry
      · simpa only [finishSplit, hrow, hparent, dif_neg hfit, fail] using h

theorem step_naturalWidths (m horizon : ℕ) (runtime : State) (reply : QueryMachine.Reply)
    (h : runtime.physical.registry.NaturalWidths)
    (hgeometry : (step m horizon runtime reply).physical.geometry.JobGeometry) :
    (step m horizon runtime reply).physical.registry.NaturalWidths := by
  cases hphase : runtime.phase <;> simp only [step, hphase] at hgeometry ⊢
  case split => exact finishSplit_naturalWidths runtime _ h hgeometry
  all_goals try simp only [finishQuotas, cacheBad, finishPermutation, checkLoads, checkAllocation,
    chooseMain, chooseInherited, selectRow, finishHeight, prepareSplit, prepareQuota, fail]
  all_goals repeat' ((try dsimp only); split)
  all_goals first | exact h | exact h.assign _ _

theorem run_naturalWidths (m horizon time : ℕ) (sample : AdaptiveQueries.Sample)
    (hgeometry : ∀ previous ≤ time, (run m horizon previous sample).physical.geometry.JobGeometry) :
    (run m horizon time sample).physical.registry.NaturalWidths := by
  induction time with
  | zero => exact Registry.empty_naturalWidths m
  | succ time ih =>
    have hold := ih (fun previous hp => hgeometry previous (hp.trans (Nat.le_succ time)))
    have hnew := hgeometry (time + 1) le_rfl
    unfold run at hnew ⊢
    rw [QueryMachine.machineState_succ] at hnew ⊢
    exact step_naturalWidths m horizon _ _ hold hnew

end

end TailPacking.ConstructionRuntime
