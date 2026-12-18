module

public import Lemmas.EncloseN

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_T_sub_A (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ 1 / (1 + y) - max 0 (1 - y) ∧ 1 / (1 + y) - max 0 (1 - y) ≤ y^2 := by
  have hpos : 0 < 1 + y := by linarith
  constructor
  · rcases le_total 1 y with h1 | h1
    · rw [max_eq_left (by linarith : 1 - y ≤ 0)]
      have h := div_nonneg (by norm_num : (0:ℝ) ≤ 1) (le_of_lt hpos)
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ 1 - y)]
      have h : 1 / (1 + y) - (1 - y) = y^2 / (1 + y) := by
        field_simp
        ring
      rw [h]
      positivity
  · rcases le_total 1 y with h1 | h1
    · rw [max_eq_left (by linarith : 1 - y ≤ 0)]
      have h : 1 / (1 + y) ≤ 1 := by
        rw [div_le_one hpos]
        linarith
      have hy1 : (1 : ℝ) ≤ y^2 := by nlinarith
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ 1 - y)]
      have h : 1 / (1 + y) - (1 - y) = y^2 / (1 + y) := by
        field_simp
        ring
      rw [h]
      have hle : y^2 / (1 + y) ≤ y^2 := by
        rw [div_le_iff₀ hpos]
        nlinarith [sq_nonneg y]
      exact hle

lemma Helper_pow_diff (N : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    (1 / (1 + y))^N - (max 0 (1 - y))^N ≤ (N:ℝ) * y^2 := by
  have hTsub : 0 ≤ 1 / (1 + y) - max 0 (1 - y) := (Helper_T_sub_A y hy).1
  have hTsub2 : 1 / (1 + y) - max 0 (1 - y) ≤ y^2 := (Helper_T_sub_A y hy).2
  have hA0 : 0 ≤ max 0 (1 - y) := le_max_left _ _
  have hA1 : max 0 (1 - y) ≤ 1 := max_le (by norm_num) (by linarith)
  have hT0 : 0 ≤ 1 / (1 + y) := by positivity
  have hT1 : 1 / (1 + y) ≤ 1 := by
    rw [div_le_one (by linarith : 0 < 1 + y)]
    linarith
  induction N with
  | zero => simp
  | succ n ih =>
      have hTA : max 0 (1 - y) ≤ 1 / (1 + y) := by linarith
      have hstep : (1 / (1 + y))^(n+1) - (max 0 (1 - y))^(n+1)
          = (1/(1+y)) * ((1/(1+y))^n - (max 0 (1-y))^n)
            + ((1/(1+y)) - max 0 (1-y)) * (max 0 (1-y))^n := by ring
      rw [hstep]
      have hnonneg : 0 ≤ (1/(1+y))^n - (max 0 (1-y))^n :=
        sub_nonneg.mpr (pow_le_pow_left₀ hA0 hTA n)
      have h1 : (1/(1+y)) * ((1/(1+y))^n - (max 0 (1-y))^n) ≤ 1 * ((n:ℝ)*y^2) :=
        mul_le_mul hT1 ih hnonneg (by norm_num)
      have h2 : ((1/(1+y)) - max 0 (1-y)) * (max 0 (1-y))^n ≤ y^2 := by
        have hpow1 : (max 0 (1-y))^n ≤ 1 := pow_le_one₀ hA0 hA1
        have h0 : 0 ≤ (max 0 (1-y))^n := pow_nonneg hA0 n
        calc ((1/(1+y)) - max 0 (1-y)) * (max 0 (1-y))^n
            ≤ y^2 * 1 := mul_le_mul hTsub2 hpow1 h0 (sq_nonneg y)
          _ = y^2 := mul_one _
      have hsum := add_le_add h1 h2
      have hcast : ((n:ℝ) + 1) * y^2 = ((n+1 : ℕ) : ℝ) * y^2 := by push_cast; ring
      calc (1/(1+y)) * ((1/(1+y))^n - (max 0 (1-y))^n)
            + ((1/(1+y)) - max 0 (1-y)) * (max 0 (1-y))^n
          ≤ 1 * ((n:ℝ)*y^2) + y^2 := hsum
        _ = ((n:ℝ)+1) * y^2 := by ring
        _ = ((n+1 : ℕ) : ℝ) * y^2 := hcast

lemma Helper_pow_err (N : ℕ) (hN : 0 < N) (u : ℝ) (hu : 0 ≤ u) :
    (max 0 (1 - u / (N:ℝ)))^N ≤ Real.exp (-u) ∧
    Real.exp (-u) ≤ 1 / (1 + u / (N:ℝ))^N ∧
    1 / (1 + u / (N:ℝ))^N - Real.exp (-u) ≤ u^2 / (N:ℝ) ∧
    Real.exp (-u) - (max 0 (1 - u / (N:ℝ)))^N ≤ u^2 / (N:ℝ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hlo, hhi⟩ := Helper_exp_sandwich N hN u u u hu (le_refl u) (le_refl u)
  have hpd := Helper_pow_diff N (u/(N:ℝ)) (div_nonneg hu (le_of_lt hNpos))
  have hpdT : (1 / (1 + u/(N:ℝ)))^N = 1 / (1 + u/(N:ℝ))^N := one_div_pow _ _
  rw [hpdT] at hpd
  have hpd2 : (N:ℝ) * (u/(N:ℝ))^2 = u^2/(N:ℝ) := by
    field_simp
  rw [hpd2] at hpd
  refine ⟨hlo, hhi, ?_, ?_⟩
  · exact le_trans (sub_le_sub_left hlo _) hpd
  · exact le_trans (sub_le_sub_right hhi _) hpd

lemma Helper_exp_neg_lip (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  rcases le_total u v with huv | huv
  · have hd : 0 ≤ v - u := by linarith
    have habs1 : |u - v| = v - u := by rw [abs_of_nonpos (by linarith)]; ring
    have hsign : 0 ≤ Real.exp (-u) - Real.exp (-v) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [habs1, abs_of_nonneg hsign]
    have hfact : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v-u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have : -u + -(v-u) = -v := by ring
      rw [this]
    rw [hfact]
    have h1 : Real.exp (-u) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 - Real.exp (-(v-u)) ≤ v - u := by
      have h := Real.add_one_le_exp (-(v-u))
      linarith
    have h3 : 0 ≤ 1 - Real.exp (-(v-u)) := by
      have h4 : Real.exp (-(v-u)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    calc Real.exp (-u) * (1 - Real.exp (-(v-u))) ≤ 1 * (1 - Real.exp (-(v-u))) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ = 1 - Real.exp (-(v-u)) := one_mul _
      _ ≤ v - u := h2
  · have hd : 0 ≤ u - v := by linarith
    have habs1 : |u - v| = u - v := abs_of_nonneg hd
    have hsign : 0 ≤ Real.exp (-v) - Real.exp (-u) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [habs1, abs_of_nonpos (by linarith : Real.exp (-u) - Real.exp (-v) ≤ 0)]
    have hneg : -(Real.exp (-u) - Real.exp (-v)) = Real.exp (-v) - Real.exp (-u) := by ring
    rw [hneg]
    have hfact : Real.exp (-v) - Real.exp (-u) = Real.exp (-v) * (1 - Real.exp (-(u-v))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have : -v + -(u-v) = -u := by ring
      rw [this]
    rw [hfact]
    have h1 : Real.exp (-v) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 - Real.exp (-(u-v)) ≤ u - v := by
      have h := Real.add_one_le_exp (-(u-v))
      linarith
    have h3 : 0 ≤ 1 - Real.exp (-(u-v)) := by
      have h4 : Real.exp (-(u-v)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    calc Real.exp (-v) * (1 - Real.exp (-(u-v))) ≤ 1 * (1 - Real.exp (-(u-v))) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ = 1 - Real.exp (-(u-v)) := one_mul _
      _ ≤ u - v := h2

lemma Helper_sandwich_err (N : ℕ) (hN : 0 < N) (p q S : ℝ)
    (hp0 : 0 ≤ p) (hpS : p ≤ S) (hSq : S ≤ q) :
    (max 0 (1 - q / (N:ℝ)))^N ≤ Real.exp (-S) ∧
    Real.exp (-S) ≤ 1 / (1 + p / (N:ℝ))^N ∧
    1 / (1 + p / (N:ℝ))^N - Real.exp (-S) ≤ q^2 / (N:ℝ) + (q - p) ∧
    Real.exp (-S) - (max 0 (1 - q / (N:ℝ)))^N ≤ q^2 / (N:ℝ) + (q - p) := by
  have hNpos : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN
  have hS0 : 0 ≤ S := le_trans hp0 hpS
  have hq0 : 0 ≤ q := le_trans hS0 hSq
  obtain ⟨hlo, hhi⟩ := Helper_exp_sandwich N hN p S q hp0 hpS hSq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := Helper_pow_err N hN p hp0
  obtain ⟨hq1, hq2, hq3, hq4⟩ := Helper_pow_err N hN q hq0
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have hlp : Real.exp (-p) - Real.exp (-S) ≤ S - p := by
      have h := (abs_le.mp (Helper_exp_neg_lip p S hp0 hS0)).2
      have h3 : |p - S| = S - p := by rw [abs_of_nonpos (by linarith)]; ring
      linarith
    have h1 : 1 / (1 + p / (N:ℝ))^N - Real.exp (-S) ≤ p^2 / (N:ℝ) + (S - p) := by linarith
    have h2 : p^2 / (N:ℝ) ≤ q^2 / (N:ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
      exact pow_le_pow_left₀ hp0 (le_trans hpS hSq) 2
    have h3 : S - p ≤ q - p := by linarith
    linarith
  · have hlp : Real.exp (-S) - Real.exp (-q) ≤ q - S := by
      have h := (abs_le.mp (Helper_exp_neg_lip S q hS0 hq0)).2
      have h3 : |S - q| = q - S := by rw [abs_of_nonpos (by linarith)]; ring
      linarith
    have h1 : Real.exp (-S) - (max 0 (1 - q / (N:ℝ)))^N ≤ (q - S) + q^2 / (N:ℝ) := by linarith
    have h2 : q - S ≤ q - p := by linarith
    linarith

def kerPq (t : Term) (l r : ℚ) : ℚ :=
  (max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1) / (2 * t.v)

def kerQq (t : Term) (l r : ℚ) : ℚ :=
  (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2 / (2 * t.v)

def kerP (t : Term) (l r : ℚ) : ℝ :=
  (max 0 ((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 : ℝ)) / (2 * (t.v : ℝ))

def kerQ (t : Term) (l r : ℚ) : ℝ :=
  ((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2 : ℝ) / (2 * (t.v : ℝ))

lemma Helper_kerPq_cast (t : Term) (l r : ℚ) : ((kerPq t l r : ℚ) : ℝ) = kerP t l r := by
  unfold kerPq kerP
  push_cast
  rfl

lemma Helper_kerQq_cast (t : Term) (l r : ℚ) : ((kerQq t l r : ℚ) : ℝ) = kerQ t l r := by
  unfold kerQq kerQ
  push_cast
  rfl

lemma Helper_kerN_cast (t : Term) (N : ℕ) (l r : ℚ) :
    ((kerN t N l r).1 : ℝ) = (max 0 (1 - kerQ t l r / (N:ℝ)))^N ∧
    ((kerN t N l r).2 : ℝ) = 1 / (1 + kerP t l r / (N:ℝ))^N := by
  have hN : kerN t N l r =
      ((max 0 (1 - kerQq t l r / (N:ℚ)))^N, 1 / (1 + kerPq t l r / (N:ℚ))^N) := by
    simp [kerN, kerPq, kerQq]
  rw [hN]
  constructor
  · simp only [Rat.cast_pow, Rat.cast_max, Rat.cast_sub, Rat.cast_one, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_zero, Helper_kerQq_cast]
  · simp only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_pow,
      Rat.cast_natCast, Helper_kerPq_cast]

lemma Helper_kerN_err (t : Term) (N : ℕ) (hN : 0 < N) (l r : ℚ) (ξ : ℝ)
    (hv : 0 < (t.v : ℝ)) (hξ : ξ ∈ Set.Icc (l:ℝ) (r:ℝ)) :
    ((kerN t N l r).1 : ℝ) ≤ Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) ∧
    Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) ≤ ((kerN t N l r).2 : ℝ) ∧
    ((kerN t N l r).2 : ℝ) - Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) ≤
      (kerQ t l r)^2/(N:ℝ) + (kerQ t l r - kerP t l r) ∧
    Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) - ((kerN t N l r).1 : ℝ) ≤
      (kerQ t l r)^2/(N:ℝ) + (kerQ t l r - kerP t l r) := by
  have hv2 : (0:ℝ) < 2 * (t.v:ℝ) := by linarith
  have hd : Inside (l - t.μ, r - t.μ) (ξ - (t.μ:ℝ)) := by
    unfold Inside
    simp only [Rat.cast_sub]
    constructor <;> linarith [hξ.1, hξ.2]
  have hsq := Helper_square_sound (l - t.μ, r - t.μ) (ξ - (t.μ:ℝ)) hd
  have hsq2 : Inside (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)) ((ξ - (t.μ:ℝ))^2) :=
    by simpa [pow_two] using hsq
  obtain ⟨hs1, hs2⟩ := hsq2
  set S : ℝ := (ξ - (t.μ:ℝ))^2 / (2*(t.v:ℝ)) with hSdef
  have hS0 : 0 ≤ S := div_nonneg (sq_nonneg _) (le_of_lt hv2)
  have hp0 : 0 ≤ kerP t l r :=
    div_nonneg (le_max_left _ _) (le_of_lt hv2)
  have hpS : kerP t l r ≤ S := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hv2)
    exact max_le (sq_nonneg _) hs1
  have hSq : S ≤ kerQ t l r := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hv2)
    exact hs2
  have hsand := Helper_sandwich_err N hN (kerP t l r) (kerQ t l r) S hp0 hpS hSq
  obtain ⟨hc1, hc2⟩ := Helper_kerN_cast t N l r
  have hSeq : Real.exp (-S) = Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) := by
    rw [hSdef]
    congr 1
    rw [neg_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc1, ← hSeq]; exact hsand.1
  · rw [hc2, ← hSeq]; exact hsand.2.1
  · rw [hc2, ← hSeq]; exact hsand.2.2.1
  · rw [hc1, ← hSeq]; exact hsand.2.2.2

end SQ6
