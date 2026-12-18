module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_centered_contDiff (B : List Term) : ContDiff ℝ ⊤ (F B) := by
  induction B with
  | nil =>
      have h : F ([] : List Term) = fun _ => (0 : ℝ) := by
        funext x; simp [F]
      rw [h]
      exact contDiff_const
  | cons t B ih =>
      have hsplit : F (t :: B) =
          fun x => (t.a : ℝ) * Real.exp (-((x - (t.μ : ℝ))^2)/(2*(t.v : ℝ))) + F B x := by
        funext x; simp [F]
      rw [hsplit]
      exact ContDiff.add (by fun_prop) ih

theorem centered (B : List Term) (c : Cell) (M2 : ℝ) (hlr : c.l < c.r)
    (hM2 : ∀ x ∈ Closed c, |iteratedDeriv 2 (F B) x| ≤ M2) :
    ∀ x ∈ Closed c,
      |F B x - (F B (mid c) + deriv (F B) (mid c) * (x - mid c))| ≤ M2/2 * (x - mid c)^2 := by
  intro x hx
  set m : ℝ := (mid c : ℝ) with hm_def
  have hlrR : (c.l : ℝ) < (c.r : ℝ) := by exact_mod_cast hlr
  have hm_eq : m = ((c.l : ℝ) + (c.r : ℝ)) / 2 := by
    rw [hm_def]
    simp [mid]
  have hm_mem : m ∈ Closed c := by
    rw [Closed, Set.mem_Icc, hm_eq]
    constructor <;> linarith
  have hm_subset : Set.uIcc m x ⊆ Closed c := by
    intro y hy
    rw [Set.mem_uIcc] at hy
    rw [Closed, Set.mem_Icc]
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · linarith [hm_mem.1]
      · linarith [hx.2]
    · constructor
      · linarith [hx.1]
      · linarith [hm_mem.2]
  by_cases hxm : x = m
  · subst hxm
    simp
  · have hne : m ≠ x := fun h => hxm h.symm
    have hcont : ContDiffOn ℝ ((1 : ℕ) + 1) (F B) (Set.uIcc m x) :=
      ((Helper_centered_contDiff B).contDiffOn (s := Set.uIcc m x)).of_le (by simp)
    obtain ⟨ξ, hξmem, hξeq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := F B) (x := x) (x₀ := m)
        (n := 1) hne hcont
    have hUD : UniqueDiffOn ℝ (Set.uIcc m x) := by
      rw [Set.uIcc]
      exact uniqueDiffOn_Icc (min_lt_max.mpr hne)
    have hiter : iteratedDerivWithin 1 (F B) (Set.uIcc m x) m = deriv (F B) m := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hUD]
      · rw [iteratedDeriv_one]
      · exact ((Helper_centered_contDiff B).contDiffAt).of_le (by simp)
      · exact Set.left_mem_uIcc
    have htaylor : taylorWithinEval (F B) 1 (Set.uIcc m x) m x =
        F B m + deriv (F B) m * (x - m) := by
      rw [taylor_within_apply, Finset.sum_range_succ]
      simp only [Finset.range_one, Finset.sum_singleton]
      rw [iteratedDerivWithin_zero, hiter]
      simp
      ring
    rw [htaylor] at hξeq
    norm_num at hξeq
    have hξuIcc : ξ ∈ Set.uIcc m x := by
      rw [Set.uIcc]
      exact Set.mem_Icc.mpr ⟨le_of_lt hξmem.1, le_of_lt hξmem.2⟩
    have hξclosed : ξ ∈ Closed c := hm_subset hξuIcc
    have hb := hM2 ξ hξclosed
    rw [hξeq, abs_div, abs_mul, abs_pow]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2, sq_abs]
    have hmul : |iteratedDeriv 2 (F B) ξ| * (x - m)^2 ≤ M2 * (x - m)^2 := by
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    calc |iteratedDeriv 2 (F B) ξ| * (x - m)^2 / 2
        ≤ M2 * (x - m)^2 / 2 := div_le_div_of_nonneg_right hmul (by norm_num)
      _ = M2 / 2 * (x - m)^2 := by ring

end SQ6
