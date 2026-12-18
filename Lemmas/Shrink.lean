module

public import Lemmas.Defs
public import Lemmas.Centered

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem shrink (B : List Term) (c : Cell) (M2 : ℝ) (hlr : c.l < c.r)
    (hM2 : ∀ x ∈ Closed c, |iteratedDeriv 2 (F B) x| ≤ M2) :
    ∀ x ∈ Closed c,
      |F B x - (F B (mid c) + deriv (F B) (mid c) * (x - mid c))| ≤ M2/2 * (rad c)^2 := by
  intro x hx
  have hcent := centered B c M2 hlr hM2 x hx
  have hmid : ((mid c : ℚ) : ℝ) = ((c.l : ℝ) + (c.r : ℝ))/2 := by
    simp [mid]
  have hm_mem : ((mid c : ℚ) : ℝ) ∈ Closed c := by
    rw [Closed, Set.mem_Icc, hmid]
    constructor <;> linarith [hx.1, hx.2]
  have hM2nonneg : 0 ≤ M2 := by
    have h := hM2 _ hm_mem
    exact le_trans (abs_nonneg _) h
  have habs : |x - (mid c : ℝ)| ≤ (rad c : ℝ) := by
    have hrad : ((rad c : ℚ) : ℝ) = ((c.r : ℝ) - (c.l : ℝ))/2 := by
      simp [rad]
    rw [hrad, hmid, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hsq : (x - (mid c : ℝ))^2 ≤ (rad c : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc |F B x - (F B (mid c) + deriv (F B) (mid c) * (x - mid c))|
      ≤ M2/2 * (x - (mid c : ℝ))^2 := hcent
    _ ≤ M2/2 * (rad c : ℝ)^2 := by
        exact mul_le_mul_of_nonneg_left hsq (by linarith)

end SQ6
