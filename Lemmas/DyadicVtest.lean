module

public import Lemmas.DyadicSign

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open SQ4
namespace SQ6

lemma Helper_bracket_vtest (B : List Term) (L R : ℚ) (N K : ℕ) (z eps m W : ℝ)
    (hv : valid B = true) (hLR : L < R) (hN : 0 < N) (hK : 0 < K)
    (heps : 0 < eps) (hm : 0 < m)
    (hgap : ((K:ℝ) + 1) * dH L R N < eps)
    (hzL : (L:ℝ) < z - eps) (hzR : z + eps < (R:ℝ))
    (hder : ∀ y : ℝ, |y - z| ≤ eps → m ≤ |deriv (F B) y| ∧ deriv (F B) y * deriv (F B) z > 0)
    (hval : ∀ x : ℝ, |x - z| ≤ eps → m * |x - z| ≤ |F B x| ∧
        (x < z → F B x * deriv (F B) z < 0) ∧ (z < x → F B x * deriv (F B) z > 0))
    (hW : W = errW B L R) (hW0 : 0 ≤ W)
    (hWm : W < (K:ℝ) * m)
    (hsl : errC1 B L R * (((2*K + 2 : ℕ) : ℝ) * dH L R N) + errE1 B L R / (N:ℝ) < m) :
    vtest B (dBrCell L R N (dI L R N K z) (dJ L R N K z)) = true := by
  have hSq : (0:ℚ) < R - L := sub_pos.mpr hLR
  have hSr : (0:ℝ) < (R:ℝ) - (L:ℝ) := by exact_mod_cast hSq
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
  have hSne : (R:ℝ) - (L:ℝ) ≠ 0 := ne_of_gt hSr
  have hh : 0 < dH L R N := div_pos hSr hNpos
  have hKpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast hK
  set h := dH L R N with hhdef
  set i := dI L R N K z with hidef
  set j := dJ L R N K z with hjdef
  obtain ⟨hi1, hij, hji, hjN, hLi, hLi', hRj, hRj'⟩ :=
    Helper_bracket_geom L R N K z eps hSr hN hK heps (by simpa [hhdef] using hgap) hzL hzR
  set Xi : ℝ := (dG L R N i : ℝ) with hXidef
  set Xj : ℝ := (dG L R N j : ℝ) with hXjdef
  have hiN : i ≤ N := le_of_lt (lt_of_lt_of_le hij hjN)
  have hKhi : (0:ℝ) < (K:ℝ) * h := mul_pos hKpos hh
  have hzXipos : 0 < z - Xi := lt_of_lt_of_le hKhi hLi
  have hzXjpos : 0 < Xj - z := lt_of_lt_of_le hKhi hRj
  have hXile : |Xi - z| ≤ eps := by
    have hx : Xi - z = -(z - Xi) := by ring
    rw [hx, abs_neg, abs_of_nonneg (le_of_lt hzXipos)]
    linarith only [hLi', hgap, hhdef]
  have hXjle : |Xj - z| ≤ eps := by
    rw [abs_of_pos hzXjpos]
    linarith only [hRj', hgap, hhdef]
  have hXilt : Xi < z := by linarith only [hzXipos]
  have hXjgt : z < Xj := by linarith only [hzXjpos]
  have hderz := hder z (by rw [sub_self, abs_zero]; exact le_of_lt heps)
  have hDz_ne : deriv (F B) z ≠ 0 := by
    intro h0; have h := hderz.2; rw [h0] at h; simp at h
  have hFXiDz : F B Xi * deriv (F B) z < 0 := (hval Xi hXile).2.1 hXilt
  have hFXjDz : F B Xj * deriv (F B) z > 0 := (hval Xj hXjle).2.2 hXjgt
  obtain ⟨hLiL, hiR⟩ := Helper_dG_bounds L R N hSq hN i hiN
  obtain ⟨hLjL, hjR⟩ := Helper_dG_bounds L R N hSq hN j hjN
  have hXiL : (L:ℝ) ≤ (dG L R N i : ℝ) := by exact_mod_cast hLiL
  have hXiR : (dG L R N i : ℝ) ≤ (R:ℝ) := by exact_mod_cast hiR
  have hXjL : (L:ℝ) ≤ (dG L R N j : ℝ) := by exact_mod_cast hLjL
  have hXjR : (dG L R N j : ℝ) ≤ (R:ℝ) := by exact_mod_cast hjR
  have hXileXi : (dG L R N i : ℝ) ≤ Xi := le_rfl
  have hXjleXj : (dG L R N j : ℝ) ≤ Xj := le_rfl
  have hlr_ij : dG L R N i ≤ dG L R N j := Helper_dG_le L R N hSq hN i j (le_of_lt hij)
  have hXileXj : Xi ≤ Xj := by simpa [hXidef, hXjdef] using hlr_ij
  have hpt_i := Helper_value_err_point B N hN L R (dG L R N i) (dG L R N i) Xi
    hXiL hXiR le_rfl hXileXi (by simp [hXidef]) hv rfl
  have hpt_j := Helper_value_err_point B N hN L R (dG L R N j) (dG L R N j) Xj
    hXjL hXjR le_rfl hXjleXj (by simp [hXjdef]) hv rfl
  have hWmul := Helper_errW_mul B L R N hNne hSne
  rw [← hW] at hWmul
  have hC0nonneg := Helper_errC0_nonneg B L R hv
  have hE0_le : errE0 B L R / (N:ℝ) ≤ W * h := by
    have h0 : 0 ≤ errC0 B L R * h := mul_nonneg hC0nonneg (le_of_lt hh)
    have h1 : errC0 B L R * h + errE0 B L R / (N:ℝ) = W * h := by
      simpa [hhdef] using hWmul
    linarith only [h0, h1]
  have hF_i_lo : (K:ℝ) * m * h ≤ |F B Xi| := by
    have h1 := (hval Xi hXile).1
    have habs : |Xi - z| = z - Xi := by
      have hx : Xi - z = -(z - Xi) := by ring
      rw [hx, abs_neg, abs_of_nonneg (le_of_lt hzXipos)]
    have h2 : (K:ℝ) * h ≤ |Xi - z| := by rw [habs]; exact hLi
    have h3 : (K:ℝ) * m * h = m * ((K:ℝ) * h) := by ring
    rw [h3]
    exact le_trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hm)) h1
  have hF_j_lo : (K:ℝ) * m * h ≤ |F B Xj| := by
    have h1 := (hval Xj hXjle).1
    have habs : |Xj - z| = Xj - z := abs_of_pos hzXjpos
    have h2 : (K:ℝ) * h ≤ |Xj - z| := by rw [habs]; exact hRj
    have h3 : (K:ℝ) * m * h = m * ((K:ℝ) * h) := by ring
    rw [h3]
    exact le_trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hm)) h1
  have hWh_lt_i : W * h < |F B Xi| := by
    have hKWh : W * h < (K:ℝ) * m * h := by
      have h1 := mul_lt_mul_of_pos_right hWm hh
      simpa [mul_assoc] using h1
    linarith only [hKWh, hF_i_lo]
  have hWh_lt_j : W * h < |F B Xj| := by
    have hKWh : W * h < (K:ℝ) * m * h := by
      have h1 := mul_lt_mul_of_pos_right hWm hh
      simpa [mul_assoc] using h1
    linarith only [hKWh, hF_j_lo]
  have hui : |((boxN B N (dG L R N i) (dG L R N i) false).1 : ℝ) - F B Xi| ≤ W * h :=
    le_trans hpt_i.1 hE0_le
  have huj : |((boxN B N (dG L R N i) (dG L R N i) false).2 : ℝ) - F B Xi| ≤ W * h :=
    le_trans hpt_i.2 hE0_le
  have hwi : |((boxN B N (dG L R N j) (dG L R N j) false).1 : ℝ) - F B Xj| ≤ W * h :=
    le_trans hpt_j.1 hE0_le
  have hwj : |((boxN B N (dG L R N j) (dG L R N j) false).2 : ℝ) - F B Xj| ≤ W * h :=
    le_trans hpt_j.2 hE0_le
  have hOpp : opp (boxN B N (dG L R N i) (dG L R N i) false)
      (boxN B N (dG L R N j) (dG L R N j) false) = true := by
    rcases lt_or_gt_of_ne hDz_ne with hneg | hpos
    · have hFXi : 0 < F B Xi := by nlinarith only [hFXiDz, hneg]
      have hFXj : F B Xj < 0 := by nlinarith only [hFXjDz, hneg]
      have hu1 : (0:ℚ) < (boxN B N (dG L R N i) (dG L R N i) false).1 := by
        have hle := (abs_le.mp hui).1
        have habs : |F B Xi| = F B Xi := abs_of_pos hFXi
        have h1 : (0:ℝ) < ((boxN B N (dG L R N i) (dG L R N i) false).1 : ℝ) := by
          linarith only [hle, hWh_lt_i, habs]
        exact_mod_cast h1
      have hw2 : (boxN B N (dG L R N j) (dG L R N j) false).2 < 0 := by
        have hle := (abs_le.mp hwj).2
        have habs : |F B Xj| = -(F B Xj) := abs_of_neg hFXj
        have h1 : ((boxN B N (dG L R N j) (dG L R N j) false).2 : ℝ) < 0 := by
          linarith only [hle, hWh_lt_j, habs]
        exact_mod_cast h1
      unfold opp
      exact decide_eq_true (Or.inr ⟨hw2, hu1⟩)
    · have hFXi : F B Xi < 0 := by nlinarith only [hFXiDz, hpos]
      have hFXj : 0 < F B Xj := by nlinarith only [hFXjDz, hpos]
      have hu2 : (boxN B N (dG L R N i) (dG L R N i) false).2 < 0 := by
        have hle := (abs_le.mp huj).2
        have habs : |F B Xi| = -(F B Xi) := abs_of_neg hFXi
        have h1 : ((boxN B N (dG L R N i) (dG L R N i) false).2 : ℝ) < 0 := by
          linarith only [hle, hWh_lt_i, habs]
        exact_mod_cast h1
      have hw1 : (0:ℚ) < (boxN B N (dG L R N j) (dG L R N j) false).1 := by
        have hle := (abs_le.mp hwi).1
        have habs : |F B Xj| = F B Xj := abs_of_pos hFXj
        have h1 : (0:ℝ) < ((boxN B N (dG L R N j) (dG L R N j) false).1 : ℝ) := by
          linarith only [hle, hWh_lt_j, habs]
        exact_mod_cast h1
      unfold opp
      exact decide_eq_true (Or.inl ⟨hu2, hw1⟩)
  have hslope := Helper_slope_err_dyadic B N hN L R (dG L R N i) (dG L R N j) Xi
    hXiL hXjR hlr_ij hXileXi hXileXj hv
  have hwidth : Xj - Xi ≤ (((2*K + 2 : ℕ) : ℝ)) * h := by
    have hsub : Xj - Xi = (((j:ℕ):ℝ) - ((i:ℕ):ℝ)) * h := by
      rw [hXjdef, hXidef, Helper_dG_cast, Helper_dG_cast]
      ring
    rw [hsub]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hh)
    have hnat : j - i ≤ 2*K + 2 := by omega
    have hcast : ((j - i : ℕ) : ℝ) ≤ (((2*K + 2 : ℕ)):ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hij)] at hcast
  have hC1n := Helper_errC1_nonneg B L R hv
  have herr_slope_le : errC1 B L R * (Xj - Xi) + errE1 B L R / (N:ℝ) ≤
      errC1 B L R * ((((2*K + 2 : ℕ)):ℝ) * h) + errE1 B L R / (N:ℝ) := by
    have h1 : errC1 B L R * (Xj - Xi) ≤ errC1 B L R * ((((2*K + 2 : ℕ)):ℝ) * h) :=
      mul_le_mul_of_nonneg_left hwidth hC1n
    linarith only [h1]
  have herr_slope_lt : errC1 B L R * (Xj - Xi) + errE1 B L R / (N:ℝ) < m :=
    lt_of_le_of_lt herr_slope_le (by simpa [hhdef] using hsl)
  have hderXi := hder Xi hXile
  have hderXine : deriv (F B) Xi ≠ 0 := by
    intro h0; have h := hderXi.1; rw [h0, abs_zero] at h; linarith only [h, hm]
  have hAway : away (boxN B N (dG L R N i) (dG L R N j) true) = true :=
    Helper_away_of_val (boxN B N (dG L R N i) (dG L R N j) true) (deriv (F B) Xi)
      (errC1 B L R * (Xj - Xi) + errE1 B L R / (N:ℝ)) hderXine
      (lt_of_lt_of_le herr_slope_lt hderXi.1) hslope.1 hslope.2
  have hNdec : decide (0 < N) = true := decide_eq_true hN
  change decide (0 < N) && (if true then
    (opp (boxN B N (dG L R N i) (dG L R N i) false)
      (boxN B N (dG L R N j) (dG L R N j) false) &&
      away (boxN B N (dG L R N i) (dG L R N j) true))
    else away (boxN B N (dG L R N i) (dG L R N j) false)) = true
  rw [hNdec, hOpp, hAway]
  rfl

end SQ6
