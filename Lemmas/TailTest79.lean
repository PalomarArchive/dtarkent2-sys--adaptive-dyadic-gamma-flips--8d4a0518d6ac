module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem tailtest_79 : away (boxN [⟨1, 0, 1⟩] 79 12 (25/2) false) = true := by
  simp [away, boxN, kerN, mul, pt]
  norm_num

end SQ6
