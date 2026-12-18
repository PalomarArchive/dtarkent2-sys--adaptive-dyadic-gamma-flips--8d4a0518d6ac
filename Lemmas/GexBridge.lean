module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

private lemma Helper_sq_d1 (c : Contract) (x : ℝ) :
    (d1Log x c.K c.T c.σ c.r c.q)^2 =
      (x - (Real.log c.K - (c.r - c.q + c.σ^2/2)*c.T))^2 / (c.σ^2 * c.T) := by
  unfold d1Log
  have hT : (Real.sqrt c.T)^2 = c.T := Real.sq_sqrt (le_of_lt c.hT)
  rw [div_pow, mul_pow, hT]
  congr 1
  ring

theorem gex_bridge (c : Contract) (hK : 0 < c.K) (x : ℝ) :
    c.gex x = Real.exp x * c.term x := by
  unfold Contract.gex Contract.gamma stdPdf Contract.term
  rw [Helper_sq_d1 c x]
  have harg :
      -((x - (Real.log c.K - (c.r - c.q + c.σ^2/2)*c.T))^2 / (c.σ^2 * c.T)) / 2 =
        -((x - (Real.log c.K - (c.r - c.q + c.σ^2/2)*c.T))^2) / (2 * (c.σ^2 * c.T)) := by
    ring
  rw [harg]
  have hx : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hq : Real.exp (-(c.q*c.T)) ≠ 0 := Real.exp_ne_zero _
  have he : Real.exp (-((x - (Real.log c.K - (c.r - c.q + c.σ^2/2)*c.T))^2) / (2 * (c.σ^2 * c.T))) ≠ 0 :=
    Real.exp_ne_zero _
  have hσ : c.σ ≠ 0 := ne_of_gt c.hσ
  have hT : c.T ≠ 0 := ne_of_gt c.hT
  have hs : Real.sqrt c.T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr c.hT)
  have hp : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

end SQ6
