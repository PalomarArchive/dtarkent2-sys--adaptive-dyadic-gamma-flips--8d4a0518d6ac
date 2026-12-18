module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

private lemma gv_sq (s : ℝ) {v : ℝ} (hv : 0 < v) :
    (Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v))^2 =
      Real.exp (-s/v) / (2*Real.pi*v) := by
  rw [div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma h_up {s v w : ℝ} (_hs : 0 ≤ s) (hv : 0 < v) (hvw : v ≤ w) (hws : w ≤ s) :
    Real.exp (-s/v) / (2*Real.pi*v) ≤ Real.exp (-s/w) / (2*Real.pi*w) := by
  have hw : 0 < w := lt_of_lt_of_le hv hvw
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : w / v ≤ Real.exp (s/v - s/w) := by
    have hexp_eq : s/v - s/w = s*(w - v)/(v*w) := by field_simp
    rw [hexp_eq]
    have h1 : w/v = 1 + (w - v)/v := by field_simp; ring
    have h2 : (w - v)/v ≤ s*(w - v)/(v*w) := by
      rw [div_le_div_iff₀ hv (by positivity)]
      have hprod : 0 ≤ (s - w) * ((w - v) * v) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (le_of_lt hv))
      nlinarith
    have h3 : (1:ℝ) + s*(w - v)/(v*w) ≤ Real.exp (s*(w - v)/(v*w)) := by
      have := Real.add_one_le_exp (s*(w - v)/(v*w))
      linarith
    linarith
  have key2 : w ≤ v * Real.exp (s/v - s/w) := by
    have := mul_le_mul_of_nonneg_right key (le_of_lt hv)
    have hl : w / v * v = w := by field_simp
    rw [hl, mul_comm] at this
    exact this
  have hExp : Real.exp (s/v - s/w) * Real.exp (-s/v) = Real.exp (-s/w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : w * Real.exp (-s/v) ≤ v * Real.exp (-s/w) := by
    have h := mul_le_mul_of_nonneg_right key2 (le_of_lt (Real.exp_pos (-s/v)))
    have hr : (v * Real.exp (s/v - s/w)) * Real.exp (-s/v) = v * Real.exp (-s/w) := by
      rw [mul_assoc, hExp]
    rwa [hr] at h
  have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt (show 0 < 2*Real.pi by positivity))
  calc Real.exp (-s/v) * (2 * Real.pi * w)
      = 2*Real.pi * (w * Real.exp (-s/v)) := by ring
    _ ≤ 2*Real.pi * (v * Real.exp (-s/w)) := h5
    _ = Real.exp (-s/w) * (2 * Real.pi * v) := by ring

private lemma h_down {s v w : ℝ} (_hs : 0 ≤ s) (hsv : s ≤ v) (hv : 0 < v) (hvw : v ≤ w) :
    Real.exp (-s/w) / (2*Real.pi*w) ≤ Real.exp (-s/v) / (2*Real.pi*v) := by
  have hw : 0 < w := lt_of_lt_of_le hv hvw
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : Real.exp (s/v - s/w) ≤ w/v := by
    have hexp_eq : s/v - s/w = s*(w - v)/(v*w) := by field_simp
    rw [hexp_eq]
    set t := s*(w - v)/(v*w) with ht
    have ht1 : t < 1 := by
      rw [ht, div_lt_one (by positivity)]
      have a : s*(w - v) ≤ v*(w - v) := mul_le_mul_of_nonneg_right hsv (by linarith)
      have b : v*(w - v) < v*w := by nlinarith [hv]
      linarith
    have hlt : 0 < 1 - t := by linarith
    have hexp_le : Real.exp t ≤ 1/(1 - t) := by
      have h1 : 1 - t ≤ Real.exp (-t) := by
        have := Real.add_one_le_exp (-t)
        linarith
      rw [Real.exp_neg] at h1
      have h := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos t))
      have hmul : Real.exp t * (1 - t) ≤ 1 := by
        rw [mul_comm (Real.exp t)]
        rwa [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos t))] at h
      rw [le_div_iff₀ hlt]
      exact hmul
    have hdiv : 1/(1 - t) ≤ w/v := by
      rw [div_le_div_iff₀ hlt hv]
      have htval : t = s*(w - v)/(v*w) := ht
      rw [htval]
      have hsub : w * (1 - s*(w - v)/(v*w)) - v = (w - v) * (v - s) / v := by
        have hv0 : v ≠ 0 := ne_of_gt hv
        have hw0 : w ≠ 0 := ne_of_gt hw
        field_simp
        ring
      have hnn : 0 ≤ (w - v) * (v - s) / v := by positivity
      linarith
    linarith
  have hExp : Real.exp (s/v - s/w) * Real.exp (-s/v) = Real.exp (-s/w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have key2 : Real.exp (-s/w) ≤ (w/v) * Real.exp (-s/v) := by
    have h := mul_le_mul_of_nonneg_right key (le_of_lt (Real.exp_pos (-s/v)))
    rwa [hExp] at h
  have h4 : v * Real.exp (-s/w) ≤ w * Real.exp (-s/v) := by
    have h := mul_le_mul_of_nonneg_right key2 (le_of_lt hv)
    have hr : (w/v) * Real.exp (-s/v) * v = w * Real.exp (-s/v) := by
      field_simp
    rw [hr] at h
    rwa [mul_comm (Real.exp (-s/w)) v] at h
  have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt (show 0 < 2*Real.pi by positivity))
  calc Real.exp (-s/w) * (2*Real.pi*v)
      = 2*Real.pi * (v * Real.exp (-s/w)) := by ring
    _ ≤ 2*Real.pi * (w * Real.exp (-s/v)) := h5
    _ = Real.exp (-s/v) * (2*Real.pi*w) := by ring

private lemma g_up {s v w : ℝ} (hs : 0 ≤ s) (hv : 0 < v) (hvw : v ≤ w) (hws : w ≤ s) :
    Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v) ≤
      Real.exp (-s/(2*w)) / Real.sqrt (2*Real.pi*w) := by
  have hw : 0 < w := lt_of_lt_of_le hv hvw
  have hsq : (Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v))^2 ≤
      (Real.exp (-s/(2*w)) / Real.sqrt (2*Real.pi*w))^2 := by
    rw [gv_sq s hv, gv_sq s hw]
    exact h_up hs hv hvw hws
  have ha : 0 ≤ Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v) :=
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.sqrt_pos.mpr (by positivity)))
  have hb : 0 ≤ Real.exp (-s/(2*w)) / Real.sqrt (2*Real.pi*w) :=
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.sqrt_pos.mpr (by positivity)))
  have := (sq_le_sq).mp hsq
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at this

private lemma g_down {s v w : ℝ} (hs : 0 ≤ s) (hsv : s ≤ v) (hv : 0 < v) (hvw : v ≤ w) :
    Real.exp (-s/(2*w)) / Real.sqrt (2*Real.pi*w) ≤
      Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v) := by
  have hw : 0 < w := lt_of_lt_of_le hv hvw
  have hsq : (Real.exp (-s/(2*w)) / Real.sqrt (2*Real.pi*w))^2 ≤
      (Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v))^2 := by
    rw [gv_sq s hw, gv_sq s hv]
    exact h_down hs hsv hv hvw
  have ha : 0 ≤ Real.exp (-s/(2*w)) / Real.sqrt (2*Real.pi*w) :=
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.sqrt_pos.mpr (by positivity)))
  have hb : 0 ≤ Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v) :=
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.sqrt_pos.mpr (by positivity)))
  have := (sq_le_sq).mp hsq
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at this

theorem variance_max (s vlo vhi : ℝ) (hs : 0 ≤ s) (hv : 0 < vlo) (hle : vlo ≤ vhi) :
    ∀ v ∈ Set.Icc vlo vhi,
      Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v) ≤
      Real.exp (-s/(2*(min (max s vlo) vhi))) /
        Real.sqrt (2*Real.pi*(min (max s vlo) vhi)) := by
  intro v hvmem
  obtain ⟨hvlov, hvvhi⟩ := hvmem
  have hvv : 0 < v := lt_of_lt_of_le hv hvlov
  by_cases h1 : s ≤ vlo
  · have hmax : max s vlo = vlo := max_eq_right h1
    have hmin : min (max s vlo) vhi = vlo := by rw [hmax]; exact min_eq_left hle
    rw [hmin]
    exact g_down hs h1 hv hvlov
  · have h1' : vlo < s := lt_of_not_ge h1
    by_cases h2 : s ≤ vhi
    · have hmax : max s vlo = s := max_eq_left (le_of_lt h1')
      have hmin : min (max s vlo) vhi = s := by rw [hmax]; exact min_eq_left h2
      rw [hmin]
      by_cases hvs : v ≤ s
      · exact g_up hs hvv hvs (le_refl s)
      · have hvs' : s < v := lt_of_not_ge hvs
        exact g_down hs (le_refl s) (lt_trans hv h1') (le_of_lt hvs')
    · have h2' : vhi < s := lt_of_not_ge h2
      have hmax : max s vlo = s := max_eq_left (le_of_lt h1')
      have hmin : min (max s vlo) vhi = vhi := by
        rw [hmax]; exact min_eq_right (le_of_lt h2')
      rw [hmin]
      exact g_up hs hvv hvvhi (le_of_lt h2')

end SQ6
