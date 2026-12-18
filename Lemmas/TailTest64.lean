module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem tailtest_64_fails : away (boxN [⟨1, 0, 1⟩] 64 12 (25/2) false) = false := by
  simp [away, boxN, kerN, mul, pt]
  norm_num

end SQ6
