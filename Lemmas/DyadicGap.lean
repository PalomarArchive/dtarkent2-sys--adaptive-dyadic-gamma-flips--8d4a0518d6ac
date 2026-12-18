module

public import Lemmas.DyadicVtest

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open SQ4
namespace SQ6

lemma Helper_gap_vtest (B : List Term) (L R : ℚ) (N K : ℕ) (t : ℕ) (Zf : Finset ℝ)
    (eps m beta W : ℝ)
    (hv : valid B = true) (hLR : L < R) (hN : 0 < N) (hK : 0 < K)
    (heps : 0 < eps) (hm : 0 < m) (hbeta : 0 < beta)
    (hgap : ((K:ℝ) + 1) * dH L R N < eps)
    (hWhbeta : W * dH L R N < beta)
    (hW : W = errW B L R) (hW0 : 0 ≤ W)
    (hWm : W < (K:ℝ) * m)
    (ht : t < N)
    (hZin : ∀ z ∈ Zf, z ∈ Set.Icc (L:ℝ) (R:ℝ) ∧ F B z = 0)
    (hZeps : ∀ z ∈ Zf, (L:ℝ) < z - eps ∧ z + eps < (R:ℝ))
    (hval : ∀ z ∈ Zf, ∀ x : ℝ, |x - z| ≤ eps → m * |x - z| ≤ |F B x| ∧
        (x < z → F B x * deriv (F B) z < 0) ∧ (z < x → F B x * deriv (F B) z > 0))
    (hbetain : ∀ x ∈ Set.Icc (L:ℝ) (R:ℝ), (∀ z ∈ Zf, eps ≤ |x - z|) → beta ≤ |F B x|)
    (hnotcov : ∀ z ∈ Zf, ¬ (dI L R N K z ≤ t ∧ t < dJ L R N K z)) :
    away (boxN B N (dG L R N t) (dG L R N (t + 1)) false) = true := by
  have hSq : (0:ℚ) < R - L := sub_pos.mpr hLR
  have hSr : (0:ℝ) < (R:ℝ) - (L:ℝ) := by exact_mod_cast hSq
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
  have hSne : (R:ℝ) - (L:ℝ) ≠ 0 := ne_of_gt hSr
  have hh : 0 < dH L R N := div_pos hSr hNpos
  have hKpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast hK
  have hKhi : (0:ℝ) < (K:ℝ) * dH L R N := mul_pos hKpos hh
  set h := dH L R N with hhdef
  have hWh0 : 0 ≤ W * h := mul_nonneg hW0 (le_of_lt hh)
  set x : ℝ := (dG L R N t : ℝ) with hxdef
  have htN : t ≤ N := le_of_lt ht
  have ht1N : t + 1 ≤ N := ht
  obtain ⟨hLt, htR⟩ := Helper_dG_bounds L R N hSq hN t htN
  obtain ⟨hLt1, ht1R⟩ := Helper_dG_bounds L R N hSq hN (t + 1) ht1N
  have hxL : (L:ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hLt
  have hxR : x ≤ (R:ℝ) := by rw [hxdef]; exact_mod_cast htR
  have hxI : x ∈ Set.Icc (L:ℝ) (R:ℝ) := ⟨hxL, hxR⟩
  have hlr_t : dG L R N t ≤ dG L R N (t + 1) :=
    Helper_dG_le L R N hSq hN t (t + 1) (by omega)
  have hxle1 : x ≤ ((dG L R N (t + 1) : ℚ) : ℝ) := by
    rw [hxdef]; exact_mod_cast hlr_t
  have hxl : ((dG L R N t : ℚ) : ℝ) ≤ x := le_rfl
  have hl1 : (L:ℝ) ≤ ((dG L R N t : ℚ) : ℝ) := by exact_mod_cast hLt
  have hr1 : ((dG L R N (t + 1) : ℚ) : ℝ) ≤ (R:ℝ) := by exact_mod_cast ht1R
  have hbox := Helper_value_err_dyadic B N hN L R (dG L R N t) (dG L R N (t + 1)) x
    hl1 hr1 hlr_t hxl hxle1 hv
  have hWmul := Helper_errW_mul B L R N hNne hSne
  rw [← hW] at hWmul
  have herr_eq : errC0 B L R * (((dG L R N (t + 1) : ℚ) : ℝ) - ((dG L R N t : ℚ) : ℝ))
      + errE0 B L R / (N:ℝ) = W * h := by
    rw [Helper_dG_succ_sub, ← hhdef]
    exact hWmul
  have hb1 : |((boxN B N (dG L R N t) (dG L R N (t + 1)) false).1 : ℝ) - F B x| ≤ W * h :=
    le_trans hbox.1 (le_of_eq herr_eq)
  have hb2 : |((boxN B N (dG L R N t) (dG L R N (t + 1)) false).2 : ℝ) - F B x| ≤ W * h :=
    le_trans hbox.2 (le_of_eq herr_eq)
  have hFbound : W * h < |F B x| := by
    by_cases hfar : ∀ z ∈ Zf, eps ≤ |x - z|
    · have h1 : beta ≤ |F B x| := hbetain x hxI hfar
      have h2 : W * h < beta := by simpa [hhdef] using hWhbeta
      linarith only [h1, h2]
    · push_neg at hfar
      obtain ⟨z, hzmem, hzlt⟩ := hfar
      have hzL := (hZeps z hzmem).1
      have hzR := (hZeps z hzmem).2
      set i := dI L R N K z with hidef
      set j := dJ L R N K z with hjdef
      have hgeom := Helper_bracket_geom L R N K z eps hSr hN hK heps
        (by simpa [hhdef] using hgap) hzL hzR
      obtain ⟨hi1, hij, hji, hjN, hLi, hLi', hRj, hRj'⟩ := hgeom
      set Xi : ℝ := (dG L R N i : ℝ) with hXidef
      set Xj : ℝ := (dG L R N j : ℝ) with hXjdef
      have hnot := hnotcov z hzmem
      have hdist : (K:ℝ) * h ≤ |x - z| := by
        by_cases hti : t < i
        · have hlt1 : dG L R N t < dG L R N i := Helper_dG_lt L R N hSq hN t i hti
          have hxXi : x < Xi := by rw [hxdef, hXidef]; exact_mod_cast hlt1
          have hXiz : Xi ≤ z := by linarith only [hLi, hKhi, hhdef, hXidef]
          have hxz : x < z := lt_of_lt_of_le hxXi hXiz
          have habs : |x - z| = z - x := by
            rw [show x - z = -(z - x) by ring, abs_neg, abs_of_nonneg (le_of_lt (by linarith only [hxz]))]
          have h1 : (K:ℝ) * h ≤ z - Xi := by linarith only [hLi, hhdef, hXidef]
          rw [habs]
          linarith only [h1, hxXi]
        · have hit : i ≤ t := le_of_not_gt hti
          have hjt : j ≤ t := by
            by_contra hcon
            have htj : t < j := lt_of_not_ge hcon
            exact hnot ⟨hit, htj⟩
          have hle1 : dG L R N j ≤ dG L R N t := Helper_dG_le L R N hSq hN j t hjt
          have hXjx : Xj ≤ x := by rw [hxdef, hXjdef]; exact_mod_cast hle1
          have hzXj : z < Xj := by linarith only [hRj, hKhi, hhdef, hXjdef]
          have hzx : z < x := lt_of_lt_of_le hzXj hXjx
          have habs : |x - z| = x - z := abs_of_pos (by linarith only [hzx])
          have h1 : (K:ℝ) * h ≤ Xj - z := by linarith only [hRj, hhdef, hXjdef]
          rw [habs]
          linarith only [h1, hXjx]
      have hvalz := (hval z hzmem x (le_of_lt hzlt)).1
      have h1 : m * ((K:ℝ) * h) ≤ |F B x| :=
        le_trans (mul_le_mul_of_nonneg_left hdist (le_of_lt hm)) hvalz
      have h2 : W * h < m * ((K:ℝ) * h) := by
        have h3 := mul_lt_mul_of_pos_right hWm hh
        nlinarith only [h3]
      linarith only [h1, h2]
  have hFne : F B x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hFbound; linarith only [hFbound, hWh0]
  exact Helper_away_of_val (boxN B N (dG L R N t) (dG L R N (t + 1)) false) (F B x) (W * h)
    hFne hFbound hb1 hb2

end SQ6
