module

public import Lemmas.EncloseN

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem robust_term (alo ahi : ℚ) (t : Term) (ha : alo ≤ t.a ∧ t.a ≤ ahi)
    (N : ℕ) (hN : 0 < N) (l r : ℚ) (x : ℝ) (hx : x ∈ Set.Icc (l:ℝ) (r:ℝ)) (hv : 0 < t.v) :
    Inside (mul (alo, ahi) (kerN t N l r))
      (t.a * Real.exp (-((x-(t.μ:ℝ))^2)/(2*(t.v:ℝ)))) := by
  have hA : Inside (alo, ahi) (t.a : ℝ) := by
    simp only [Inside]
    constructor
    · exact_mod_cast ha.1
    · exact_mod_cast ha.2
  have hvR : 0 < (t.v : ℝ) := by exact_mod_cast hv
  have hK : Inside (kerN t N l r) (Real.exp (-((x-(t.μ:ℝ))^2)/(2*(t.v:ℝ)))) :=
    Helper_ker_sound t N hN l r x hvR hx
  exact Helper_mul_sound (alo, ahi) (kerN t N l r) (t.a : ℝ)
    (Real.exp (-((x-(t.μ:ℝ))^2)/(2*(t.v:ℝ)))) hA hK

end SQ6
