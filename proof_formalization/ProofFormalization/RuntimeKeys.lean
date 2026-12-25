import ProofFormalization.AllocationMeasurability

/-! Disjoint business-coordinate names for the actual construction. -/

namespace TailPacking.RuntimeKeys

open PackingState

def quota (key : PieceId) : ℕ := 4 * ProtocolMeasurability.pieceCode key
def permutation (bin : ℕ) : ℕ := 4 * bin + 1
def mainHeight (first : ℕ) : ℕ := 4 * first + 2
def endpointSplit (first : ℕ) : ℕ := 4 * first + 3

theorem quota_injective : Function.Injective quota := by
  intro left right h
  apply ProtocolMeasurability.pieceCode_injective
  unfold quota at h
  omega

theorem permutation_injective : Function.Injective permutation := by
  intro left right h
  unfold permutation at h
  omega

theorem mainHeight_injective : Function.Injective mainHeight := by
  intro left right h
  unfold mainHeight at h
  omega

theorem endpointSplit_injective : Function.Injective endpointSplit := by
  intro left right h
  unfold endpointSplit at h
  omega

theorem quota_ne_permutation (key : PieceId) (bin : ℕ) : quota key ≠ permutation bin := by
  unfold quota permutation
  omega

theorem quota_ne_mainHeight (key : PieceId) (first : ℕ) : quota key ≠ mainHeight first := by
  unfold quota mainHeight
  omega

theorem quota_ne_endpointSplit (key : PieceId) (first : ℕ) : quota key ≠ endpointSplit first := by
  unfold quota endpointSplit
  omega

theorem permutation_ne_mainHeight (bin first : ℕ) : permutation bin ≠ mainHeight first := by
  unfold permutation mainHeight
  omega

theorem permutation_ne_endpointSplit (bin first : ℕ) : permutation bin ≠ endpointSplit first := by
  unfold permutation endpointSplit
  omega

theorem mainHeight_ne_endpointSplit (first other : ℕ) : mainHeight first ≠ endpointSplit other := by
  unfold mainHeight endpointSplit
  omega

end TailPacking.RuntimeKeys
