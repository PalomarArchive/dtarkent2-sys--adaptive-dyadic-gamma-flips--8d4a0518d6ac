module

public import Lemmas.GexBridge

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem gex_zero_iff (c : Contract) (hK : 0 < c.K) (x : ℝ) :
    c.gex x = 0 ↔ c.term x = 0 := by
  rw [gex_bridge c hK x]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 (Real.exp_ne_zero x)
    · exact h2
  · intro h
    rw [h]
    simp

end SQ6
