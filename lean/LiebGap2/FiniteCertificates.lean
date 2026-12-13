module

public import LiebGap2.SpecGates

@[expose] public section

namespace LiebGap2

set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 600 in
theorem catalogue : SpecGate.finite_catalogue_and_certificates := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · simp only [List.map_cons, List.map_nil]
    norm_num
  · intro b k hk
    rw [le_div_iff₀ hk, le_div_iff₀ hk]
    constructor <;> constructor <;> intro h <;> linarith

end LiebGap2
