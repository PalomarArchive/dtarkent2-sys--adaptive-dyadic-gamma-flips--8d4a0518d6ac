module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_mul_pt_lo_pos (a lo hi : ℚ) (ha : 0 < a) (hlo : 0 < lo) (hhi : 0 < hi) :
    0 < (mul (pt a) (lo, hi)).1 := by
  have h1 : 0 < a * lo := mul_pos ha hlo
  have h2 : 0 < a * hi := mul_pos ha hhi
  unfold mul pt
  dsimp only
  exact lt_min (lt_min h1 h2) (lt_min h1 h2)

theorem tail_positive (t : Term) (N : ℕ) (hN : 0 < N) (l r : ℚ)
    (hv : 0 < t.v) (ha : 0 < t.a) (hq : qCell t l r < (N : ℚ)) :
    0 < (boxN [t] N l r false).1 := by
  have hNq : (0:ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hden : (0:ℚ) < 2 * t.v := by linarith
  have hlo : 0 < (max 0 (1 - qCell t l r / (N : ℚ))) ^ N := by
    have hfrac : qCell t l r / (N : ℚ) < 1 := (div_lt_one hNq).mpr hq
    have hpos1 : 0 < 1 - qCell t l r / (N : ℚ) := by linarith
    rw [max_eq_right (le_of_lt hpos1)]
    exact pow_pos hpos1 N
  have hhi : 0 < 1 / (1 + ((max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 / (2 * t.v)) / (N : ℚ))) ^ N := by
    have hp0 : 0 ≤ (max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 / (2 * t.v)) :=
      div_nonneg (le_max_left _ _) (le_of_lt hden)
    have hdiv : 0 ≤ ((max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 / (2 * t.v)) / (N : ℚ)) :=
      div_nonneg hp0 (le_of_lt hNq)
    have hbase : 0 < 1 + ((max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 / (2 * t.v)) / (N : ℚ)) := by linarith
    exact one_div_pos.mpr (pow_pos hbase N)
  have hbox : boxN [t] N l r false = mul (pt t.a) (kerN t N l r) := by
    simp [boxN]
  rw [hbox]
  have hlo' : 0 < (kerN t N l r).1 := by
    simpa [kerN, qCell] using hlo
  have hhi' : 0 < (kerN t N l r).2 := by
    simpa [kerN] using hhi
  exact Helper_mul_pt_lo_pos t.a (kerN t N l r).1 (kerN t N l r).2 ha hlo' hhi'

end SQ6
