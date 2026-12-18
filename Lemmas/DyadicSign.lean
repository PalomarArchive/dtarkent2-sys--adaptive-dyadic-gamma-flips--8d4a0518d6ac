module

public import Lemmas.DyadicBuild

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open SQ4
namespace SQ6

lemma Helper_dG_succ_sub (L R : ℚ) (N : ℕ) (t : ℕ) :
    ((dG L R N (t+1) : ℚ) : ℝ) - ((dG L R N t : ℚ) : ℝ) = dH L R N := by
  rw [Helper_dG_cast, Helper_dG_cast]; push_cast; ring

lemma Helper_dG_bounds (L R : ℚ) (N : ℕ) (hS : 0 < R - L) (hN : 0 < N) (t : ℕ) (ht : t ≤ N) :
    L ≤ dG L R N t ∧ dG L R N t ≤ R := by
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  constructor
  · have h := Helper_dG_le L R N hS hN 0 t (by omega)
    rwa [Helper_dG_zero L R N] at h
  · have h := Helper_dG_le L R N hS hN t N ht
    rwa [Helper_dG_N L R N hNq] at h

lemma Helper_errW_mul (B : List Term) (L R : ℚ) (N : ℕ) (hN : (N:ℝ) ≠ 0)
    (hS : (R:ℝ) - (L:ℝ) ≠ 0) :
    errC0 B L R * dH L R N + errE0 B L R / (N:ℝ) = errW B L R * dH L R N := by
  unfold errW dH
  field_simp

lemma Helper_list_sum_nonneg (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.sum_cons]
      exact add_nonneg (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma Helper_bandD_nonneg (t : Term) (L R : ℚ) (hv : 0 < (t.v:ℝ)) : 0 ≤ bandD t L R :=
  div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (le_of_lt hv)

lemma Helper_bandQ_nonneg (t : Term) (L R : ℚ) (hv : 0 < (t.v:ℝ)) : 0 ≤ bandQ t L R :=
  div_nonneg (sq_nonneg _) (by linarith)

lemma Helper_errC0_nonneg (B : List Term) (L R : ℚ) (hv : valid B = true) : 0 ≤ errC0 B L R := by
  unfold errC0
  apply Helper_list_sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  have hvpos := Helper_valid_pos B hv t ht
  have hD := Helper_bandD_nonneg t L R hvpos
  exact mul_nonneg (abs_nonneg _) (by linarith)

lemma Helper_errE0_nonneg (B : List Term) (L R : ℚ) (hv : valid B = true) : 0 ≤ errE0 B L R := by
  unfold errE0
  apply Helper_list_sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  have hvpos := Helper_valid_pos B hv t ht
  exact mul_nonneg (abs_nonneg _) (sq_nonneg _)

lemma Helper_errC1_nonneg (B : List Term) (L R : ℚ) (hv : valid B = true) : 0 ≤ errC1 B L R := by
  unfold errC1
  apply Helper_list_sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  have hvpos := Helper_valid_pos B hv t ht
  have hD := Helper_bandD_nonneg t L R hvpos
  have h1 : 0 ≤ 1/(t.v:ℝ) := div_nonneg (by norm_num) (le_of_lt hvpos)
  exact mul_nonneg (abs_nonneg _) (by nlinarith)

lemma Helper_errE1_nonneg (B : List Term) (L R : ℚ) (hv : valid B = true) : 0 ≤ errE1 B L R := by
  unfold errE1
  apply Helper_list_sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  have hvpos := Helper_valid_pos B hv t ht
  have hD := Helper_bandD_nonneg t L R hvpos
  have hQ2 : 0 ≤ (bandQ t L R)^2 := sq_nonneg _
  exact mul_nonneg (abs_nonneg _) (mul_nonneg hD hQ2)

lemma Helper_errW_nonneg (B : List Term) (L R : ℚ) (hv : valid B = true)
    (hS : (0:ℝ) < (R:ℝ) - (L:ℝ)) : 0 ≤ errW B L R := by
  unfold errW
  have h1 := Helper_errC0_nonneg B L R hv
  have h2 := Helper_errE0_nonneg B L R hv
  have h3 : 0 ≤ errE0 B L R / ((R:ℝ) - (L:ℝ)) := div_nonneg h2 (le_of_lt hS)
  linarith

lemma Helper_away_of_val (u : Box) (x e : ℝ) (hne : x ≠ 0) (he : e < |x|)
    (h1 : |(u.1:ℝ) - x| ≤ e) (h2 : |(u.2:ℝ) - x| ≤ e) : away u = true := by
  rcases lt_or_gt_of_ne hne with hx | hx
  · have h2' : (u.2:ℝ) < 0 := by
      have hle := (abs_le.mp h2).2
      have hxabs : |x| = -x := abs_of_neg hx
      linarith
    have hq : u.2 < 0 := by exact_mod_cast h2'
    unfold away
    exact decide_eq_true (Or.inr hq)
  · have h1' : (0:ℝ) < (u.1:ℝ) := by
      have hle := (abs_le.mp h1).1
      have hxabs : |x| = x := abs_of_pos hx
      linarith
    have hq : (0:ℚ) < u.1 := by exact_mod_cast h1'
    unfold away
    exact decide_eq_true (Or.inl hq)

lemma Helper_opp_pos_neg (u w : Box) (xl xr el er : ℝ)
    (hr : xr < 0) (hel : el < xl)
    (hul : |(u.1:ℝ) - xl| ≤ el) (hwr : |(w.2:ℝ) - xr| ≤ er) (her : er < -xr) :
    opp u w = true := by
  have hu1 : (0:ℝ) < (u.1:ℝ) := by
    have h := (abs_le.mp hul).1
    linarith
  have hw2 : (w.2:ℝ) < 0 := by
    have h := (abs_le.mp hwr).2
    linarith
  have hu1q : (0:ℚ) < u.1 := by exact_mod_cast hu1
  have hw2q : w.2 < 0 := by exact_mod_cast hw2
  unfold opp
  exact decide_eq_true (Or.inr ⟨hw2q, hu1q⟩)

lemma Helper_opp_neg_pos (u w : Box) (xl xr el er : ℝ)
    (hl : xl < 0) (her : er < xr)
    (hul : |(u.2:ℝ) - xl| ≤ el) (hwr : |(w.1:ℝ) - xr| ≤ er) (hel : el < -xl) :
    opp u w = true := by
  have hu2 : (u.2:ℝ) < 0 := by
    have h := (abs_le.mp hul).2
    linarith
  have hw1 : (0:ℝ) < (w.1:ℝ) := by
    have h := (abs_le.mp hwr).1
    linarith
  have hu2q : u.2 < 0 := by exact_mod_cast hu2
  have hw1q : (0:ℚ) < w.1 := by exact_mod_cast hw1
  unfold opp
  exact decide_eq_true (Or.inl ⟨hu2q, hw1q⟩)

end SQ6
