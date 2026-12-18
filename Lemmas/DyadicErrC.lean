module

public import Lemmas.DyadicErrB

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_mul_pt_fst_cast (a : ℚ) (u : Box) :
    ((mul (pt a) u).1 : ℝ) = min ((a:ℝ) * (u.1:ℝ)) ((a:ℝ) * (u.2:ℝ)) := by
  unfold mul pt
  dsimp only
  simp only [Rat.cast_min, Rat.cast_mul]
  rw [min_self]

lemma Helper_mul_pt_snd_cast (a : ℚ) (u : Box) :
    ((mul (pt a) u).2 : ℝ) = max ((a:ℝ) * (u.1:ℝ)) ((a:ℝ) * (u.2:ℝ)) := by
  unfold mul pt
  dsimp only
  simp only [Rat.cast_max, Rat.cast_mul]
  rw [max_self]

lemma Helper_abs_min_sub_le (x y z B : ℝ) (hx : |x - z| ≤ B) (hy : |y - z| ≤ B) :
    |min x y - z| ≤ B := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact hx
  · rw [min_eq_right h]; exact hy

lemma Helper_abs_max_sub_le (x y z B : ℝ) (hx : |x - z| ≤ B) (hy : |y - z| ≤ B) :
    |max x y - z| ≤ B := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

lemma Helper_term_box_err (t : Term) (N : ℕ) (hN : 0 < N) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ)) (hv : 0 < (t.v:ℝ)) :
    |((mul (pt t.a) (kerN t N l r)).1 : ℝ) - (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ)))| ≤
        |(t.a:ℝ)| * bandErr t L R N l r ∧
    |((mul (pt t.a) (kerN t N l r)).2 : ℝ) - (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ)))| ≤
        |(t.a:ℝ)| * bandErr t L R N l r := by
  set E : ℝ := Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) with hEdef
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Helper_kerN_err_band t N hN L R l r ξ hlL hrR hlr hξl hξr hv
  have hA0 : 0 ≤ |(t.a:ℝ)| := abs_nonneg _
  have hLo : |((kerN t N l r).1 : ℝ) - E| ≤ bandErr t L R N l r := by
    have hle : ((kerN t N l r).1 : ℝ) - E ≤ 0 := by linarith [hb1]
    rw [abs_of_nonpos hle]
    linarith [hb4]
  have hHi : |((kerN t N l r).2 : ℝ) - E| ≤ bandErr t L R N l r := by
    have hge : 0 ≤ ((kerN t N l r).2 : ℝ) - E := by linarith [hb2]
    rw [abs_of_nonneg hge]
    linarith [hb3]
  have hm1 : |(t.a:ℝ) * ((kerN t N l r).1 : ℝ) - (t.a:ℝ) * E| ≤ |(t.a:ℝ)| * bandErr t L R N l r := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hLo hA0
  have hm2 : |(t.a:ℝ) * ((kerN t N l r).2 : ℝ) - (t.a:ℝ) * E| ≤ |(t.a:ℝ)| * bandErr t L R N l r := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hHi hA0
  constructor
  · rw [Helper_mul_pt_fst_cast (t.a) (kerN t N l r)]
    exact Helper_abs_min_sub_le _ _ _ _ hm1 hm2
  · rw [Helper_mul_pt_snd_cast (t.a) (kerN t N l r)]
    exact Helper_abs_max_sub_le _ _ _ _ hm1 hm2

lemma Helper_boxN_false (B : List Term) (N : ℕ) (l r : ℚ) :
    boxN B N l r false =
      (B.map fun t => mul (pt t.a) (kerN t N l r)).foldr
        (fun u w => (u.1 + w.1, u.2 + w.2)) (0, 0) := by
  simp [boxN]

lemma Helper_mul_cast_fst (u w : Box) :
    ((mul u w).1 : ℝ) =
      min (min ((u.1:ℝ) * (w.1:ℝ)) ((u.1:ℝ) * (w.2:ℝ)))
        (min ((u.2:ℝ) * (w.1:ℝ)) ((u.2:ℝ) * (w.2:ℝ))) := by
  unfold mul
  dsimp only
  simp only [Rat.cast_min, Rat.cast_mul]

lemma Helper_mul_cast_snd (u w : Box) :
    ((mul u w).2 : ℝ) =
      max (max ((u.1:ℝ) * (w.1:ℝ)) ((u.1:ℝ) * (w.2:ℝ)))
        (max ((u.2:ℝ) * (w.1:ℝ)) ((u.2:ℝ) * (w.2:ℝ))) := by
  unfold mul
  dsimp only
  simp only [Rat.cast_max, Rat.cast_mul]

lemma Helper_abs_four_min (c1 c2 c3 c4 z B : ℝ)
    (h1 : |c1 - z| ≤ B) (h2 : |c2 - z| ≤ B) (h3 : |c3 - z| ≤ B) (h4 : |c4 - z| ≤ B) :
    |min (min c1 c2) (min c3 c4) - z| ≤ B :=
  Helper_abs_min_sub_le _ _ _ _
    (Helper_abs_min_sub_le _ _ _ _ h1 h2) (Helper_abs_min_sub_le _ _ _ _ h3 h4)

lemma Helper_abs_four_max (c1 c2 c3 c4 z B : ℝ)
    (h1 : |c1 - z| ≤ B) (h2 : |c2 - z| ≤ B) (h3 : |c3 - z| ≤ B) (h4 : |c4 - z| ≤ B) :
    |max (max c1 c2) (max c3 c4) - z| ≤ B :=
  Helper_abs_max_sub_le _ _ _ _
    (Helper_abs_max_sub_le _ _ _ _ h1 h2) (Helper_abs_max_sub_le _ _ _ _ h3 h4)

lemma Helper_list_err (B : List Term) (N : ℕ) (hN : 0 < N) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ))
    (hv : ∀ t ∈ B, 0 < (t.v:ℝ)) :
    |((boxN B N l r false).1 : ℝ) - F B ξ| ≤
        (B.map fun t => |(t.a:ℝ)| * bandErr t L R N l r).sum ∧
    |((boxN B N l r false).2 : ℝ) - F B ξ| ≤
        (B.map fun t => |(t.a:ℝ)| * bandErr t L R N l r).sum := by
  induction B with
  | nil =>
      simp [boxN, F]
  | cons t ts ih =>
      have hvt : 0 < (t.v:ℝ) := hv t (by simp)
      have hvts : ∀ s ∈ ts, 0 < (s.v:ℝ) := fun s hs => hv s (by simp [hs])
      obtain ⟨ih1, ih2⟩ := ih hvts
      obtain ⟨hterm1, hterm2⟩ := Helper_term_box_err t N hN L R l r ξ hlL hrR hlr hξl hξr hvt
      have hbox1 : ((boxN (t::ts) N l r false).1 : ℝ)
          = ((mul (pt t.a) (kerN t N l r)).1 : ℝ) + ((boxN ts N l r false).1 : ℝ) := by
        simp [boxN, Rat.cast_add]
      have hbox2 : ((boxN (t::ts) N l r false).2 : ℝ)
          = ((mul (pt t.a) (kerN t N l r)).2 : ℝ) + ((boxN ts N l r false).2 : ℝ) := by
        simp [boxN, Rat.cast_add]
      have hF : F (t::ts) ξ = (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) + F ts ξ := by
        simp [F, List.map_cons, List.sum_cons]
      have hsum : ((t::ts).map fun t => |(t.a:ℝ)| * bandErr t L R N l r).sum
          = |(t.a:ℝ)| * bandErr t L R N l r
            + (ts.map fun t => |(t.a:ℝ)| * bandErr t L R N l r).sum := by
        simp
      constructor
      · rw [hbox1, hF, hsum]
        have hre : ((mul (pt t.a) (kerN t N l r)).1 : ℝ) + ((boxN ts N l r false).1 : ℝ)
            - ((t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) + F ts ξ)
            = (((mul (pt t.a) (kerN t N l r)).1 : ℝ)
                - (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))))
              + (((boxN ts N l r false).1 : ℝ) - F ts ξ) := by ring
        rw [hre]
        exact le_trans (abs_add_le _ _) (add_le_add hterm1 ih1)
      · rw [hbox2, hF, hsum]
        have hre : ((mul (pt t.a) (kerN t N l r)).2 : ℝ) + ((boxN ts N l r false).2 : ℝ)
            - ((t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) + F ts ξ)
            = (((mul (pt t.a) (kerN t N l r)).2 : ℝ)
                - (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))))
              + (((boxN ts N l r false).2 : ℝ) - F ts ξ) := by ring
        rw [hre]
        exact le_trans (abs_add_le _ _) (add_le_add hterm2 ih2)

lemma Helper_slope_box_err (t : Term) (N : ℕ) (hN : 0 < N) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ)) (hv : 0 < (t.v:ℝ)) :
    |((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).1 : ℝ)
        - (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) * (((t.μ:ℝ) - ξ)/(t.v:ℝ))| ≤
      |(t.a:ℝ)| * (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ)) ∧
    |((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).2 : ℝ)
        - (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) * (((t.μ:ℝ) - ξ)/(t.v:ℝ))| ≤
      |(t.a:ℝ)| * (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ)) := by
  have hvpos : 0 < (t.v:ℝ) := hv
  have hlv : (l:ℝ) ≤ (r:ℝ) := by exact_mod_cast hlr
  have hlrR : (l:ℝ) ≤ (R:ℝ) := le_trans hlv hrR
  have hrL : (L:ℝ) ≤ (r:ℝ) := le_trans hlL hlv
  have hw0 : 0 ≤ (r:ℝ) - (l:ℝ) := by linarith
  have hM0 : 0 ≤ bandM t L R := le_trans (abs_nonneg ((L:ℝ) - (t.μ:ℝ))) (le_max_left _ _)
  have hD0 : 0 ≤ bandD t L R := div_nonneg hM0 (le_of_lt hvpos)
  have hQ0 : 0 ≤ bandQ t L R := div_nonneg (sq_nonneg _) (by linarith : (0:ℝ) ≤ 2*(t.v:ℝ))
  have hN0 : (0:ℝ) ≤ (N:ℝ) := le_of_lt (Nat.cast_pos.mpr hN)
  have herr0 : 0 ≤ bandErr t L R N l r := by
    unfold bandErr
    have h1 : 0 ≤ (bandQ t L R)^2/(N:ℝ) := div_nonneg (sq_nonneg _) hN0
    have h2 : 0 ≤ 2 * bandD t L R * ((r:ℝ)-(l:ℝ)) := by
      have hm := mul_nonneg hD0 hw0
      nlinarith
    linarith
  set E : ℝ := Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) with hEdef
  set y : ℝ := ((t.μ:ℝ) - ξ)/(t.v:ℝ) with hydef
  obtain ⟨hb1, hb2⟩ := Helper_term_box_err t N hN L R l r ξ hlL hrR hlr hξl hξr hv
  rw [← hEdef] at hb1 hb2
  have hEpos : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hEdef, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h2 : 0 < 2*(t.v:ℝ) := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_of_lt h2)
  have hEabs : |E| = E := abs_of_pos hEpos
  have hAE : |(t.a:ℝ) * E| ≤ |(t.a:ℝ)| := by
    rw [abs_mul, hEabs]
    calc |(t.a:ℝ)| * E ≤ |(t.a:ℝ)| * 1 := mul_le_mul_of_nonneg_left hE1 (abs_nonneg _)
      _ = |(t.a:ℝ)| := mul_one _
  have hsl1 : |((t.μ:ℝ) - (r:ℝ))/(t.v:ℝ)| ≤ bandD t L R := by
    rw [abs_div, abs_of_pos hvpos]
    unfold bandD
    apply div_le_div_of_nonneg_right _ (le_of_lt hvpos)
    have h := Helper_abs_sub_le_bandM t L R (r:ℝ) hrL hrR
    rw [abs_sub_comm]
    exact h
  have hsl2 : |((t.μ:ℝ) - (l:ℝ))/(t.v:ℝ)| ≤ bandD t L R := by
    rw [abs_div, abs_of_pos hvpos]
    unfold bandD
    apply div_le_div_of_nonneg_right _ (le_of_lt hvpos)
    have h := Helper_abs_sub_le_bandM t L R (l:ℝ) hlL hlrR
    rw [abs_sub_comm]
    exact h
  have hdiff1 : |((t.μ:ℝ) - (r:ℝ))/(t.v:ℝ) - y| ≤ ((r:ℝ) - (l:ℝ))/(t.v:ℝ) := by
    rw [hydef]
    have heq : ((t.μ:ℝ) - (r:ℝ))/(t.v:ℝ) - ((t.μ:ℝ) - ξ)/(t.v:ℝ) = (ξ - (r:ℝ))/(t.v:ℝ) := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hvpos]
    apply div_le_div_of_nonneg_right _ (le_of_lt hvpos)
    rw [abs_of_nonpos (by linarith : ξ - (r:ℝ) ≤ 0)]
    linarith
  have hdiff2 : |((t.μ:ℝ) - (l:ℝ))/(t.v:ℝ) - y| ≤ ((r:ℝ) - (l:ℝ))/(t.v:ℝ) := by
    rw [hydef]
    have heq : ((t.μ:ℝ) - (l:ℝ))/(t.v:ℝ) - ((t.μ:ℝ) - ξ)/(t.v:ℝ) = (ξ - (l:ℝ))/(t.v:ℝ) := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hvpos]
    apply div_le_div_of_nonneg_right _ (le_of_lt hvpos)
    rw [abs_of_nonneg (by linarith : 0 ≤ ξ - (l:ℝ))]
    linarith
  have hcorner : ∀ vx sx : ℝ, |vx - (t.a:ℝ)*E| ≤ |(t.a:ℝ)| * bandErr t L R N l r →
      |sx| ≤ bandD t L R → |sx - y| ≤ ((r:ℝ)-(l:ℝ))/(t.v:ℝ) →
      |vx * sx - (t.a:ℝ) * E * y| ≤
        |(t.a:ℝ)| * (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ)) := by
    intro vx sx hvx hsx hsy
    have h1 : vx * sx - (t.a:ℝ) * E * y = (vx - (t.a:ℝ)*E)*sx + ((t.a:ℝ)*E)*(sx - y) := by ring
    rw [h1]
    have h2 : |(vx - (t.a:ℝ)*E)*sx| ≤ |(t.a:ℝ)| * bandErr t L R N l r * bandD t L R := by
      rw [abs_mul]
      exact mul_le_mul hvx hsx (abs_nonneg sx) (mul_nonneg (abs_nonneg _) herr0)
    have h3 : |((t.a:ℝ)*E)*(sx - y)| ≤ |(t.a:ℝ)| * (((r:ℝ)-(l:ℝ))/(t.v:ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul hAE hsy (abs_nonneg _) (abs_nonneg _)
    have h4 := abs_add_le ((vx - (t.a:ℝ)*E)*sx) (((t.a:ℝ)*E)*(sx - y))
    have hrw : |(t.a:ℝ)| * bandErr t L R N l r * bandD t L R
        + |(t.a:ℝ)| * (((r:ℝ)-(l:ℝ))/(t.v:ℝ))
        = |(t.a:ℝ)| * (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ)) := by
      rw [mul_add]
      congr 1
      ring
    linarith
  have hcast1 : ((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).1 : ℝ)
      = min (min (((mul (pt t.a) (kerN t N l r)).1 : ℝ) * (((t.μ:ℝ) - (r:ℝ))/(t.v:ℝ)))
              (((mul (pt t.a) (kerN t N l r)).1 : ℝ) * (((t.μ:ℝ) - (l:ℝ))/(t.v:ℝ))))
            (min (((mul (pt t.a) (kerN t N l r)).2 : ℝ) * (((t.μ:ℝ) - (r:ℝ))/(t.v:ℝ)))
              (((mul (pt t.a) (kerN t N l r)).2 : ℝ) * (((t.μ:ℝ) - (l:ℝ))/(t.v:ℝ)))) := by
    rw [Helper_mul_cast_fst]
    push_cast
    rfl
  have hcast2 : ((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).2 : ℝ)
      = max (max (((mul (pt t.a) (kerN t N l r)).1 : ℝ) * (((t.μ:ℝ) - (r:ℝ))/(t.v:ℝ)))
              (((mul (pt t.a) (kerN t N l r)).1 : ℝ) * (((t.μ:ℝ) - (l:ℝ))/(t.v:ℝ))))
            (max (((mul (pt t.a) (kerN t N l r)).2 : ℝ) * (((t.μ:ℝ) - (r:ℝ))/(t.v:ℝ)))
              (((mul (pt t.a) (kerN t N l r)).2 : ℝ) * (((t.μ:ℝ) - (l:ℝ))/(t.v:ℝ)))) := by
    rw [Helper_mul_cast_snd]
    push_cast
    rfl
  have hv1 : |((mul (pt t.a) (kerN t N l r)).1 : ℝ) - (t.a:ℝ)*E| ≤ |(t.a:ℝ)| * bandErr t L R N l r := hb1
  have hv2 : |((mul (pt t.a) (kerN t N l r)).2 : ℝ) - (t.a:ℝ)*E| ≤ |(t.a:ℝ)| * bandErr t L R N l r := hb2
  have hz : (t.a:ℝ) * E * y
      = (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) * (((t.μ:ℝ) - ξ)/(t.v:ℝ)) := by
    rw [hEdef, hydef]
  constructor
  · rw [hcast1, ← hz]
    exact Helper_abs_four_min _ _ _ _ _ _
      (hcorner _ _ hv1 hsl1 hdiff1) (hcorner _ _ hv1 hsl2 hdiff2)
      (hcorner _ _ hv2 hsl1 hdiff1) (hcorner _ _ hv2 hsl2 hdiff2)
  · rw [hcast2, ← hz]
    exact Helper_abs_four_max _ _ _ _ _ _
      (hcorner _ _ hv1 hsl1 hdiff1) (hcorner _ _ hv1 hsl2 hdiff2)
      (hcorner _ _ hv2 hsl1 hdiff1) (hcorner _ _ hv2 hsl2 hdiff2)

lemma Helper_boxN_true (B : List Term) (N : ℕ) (l r : ℚ) :
    boxN B N l r true =
      (B.map fun t => mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).foldr
        (fun u w => (u.1 + w.1, u.2 + w.2)) (0, 0) := by
  simp [boxN]

lemma Helper_list_slope_err (B : List Term) (N : ℕ) (hN : 0 < N) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ))
    (hv : ∀ t ∈ B, 0 < (t.v:ℝ)) :
    |((boxN B N l r true).1 : ℝ) - deriv (F B) ξ| ≤
        (B.map fun t => |(t.a:ℝ)| * (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ))).sum ∧
    |((boxN B N l r true).2 : ℝ) - deriv (F B) ξ| ≤
        (B.map fun t => |(t.a:ℝ)| * (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ))).sum := by
  induction B with
  | nil =>
      have hpos0 : ∀ t ∈ ([] : List Term), 0 < (t.v:ℝ) := by
        intro t ht; simp at ht
      have hd := Helper_F_deriv [] ξ hpos0
      rw [hd]
      simp [boxN]
  | cons t ts ih =>
      have hvt : 0 < (t.v:ℝ) := hv t (by simp)
      have hvts : ∀ s ∈ ts, 0 < (s.v:ℝ) := fun s hs => hv s (by simp [hs])
      obtain ⟨ih1, ih2⟩ := ih hvts
      obtain ⟨hterm1, hterm2⟩ := Helper_slope_box_err t N hN L R l r ξ hlL hrR hlr hξl hξr hvt
      have hbox1 : ((boxN (t::ts) N l r true).1 : ℝ)
          = ((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).1 : ℝ)
            + ((boxN ts N l r true).1 : ℝ) := by
        simp [boxN, Rat.cast_add]
      have hbox2 : ((boxN (t::ts) N l r true).2 : ℝ)
          = ((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).2 : ℝ)
            + ((boxN ts N l r true).2 : ℝ) := by
        simp [boxN, Rat.cast_add]
      have hderiv : deriv (F (t::ts)) ξ
          = (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) * (((t.μ:ℝ) - ξ)/(t.v:ℝ))
            + deriv (F ts) ξ := by
        rw [Helper_F_deriv (t::ts) ξ hv, Helper_F_deriv ts ξ hvts]
        simp [List.map_cons, List.sum_cons, termDeriv]
      have hsum : ((t::ts).map fun t => |(t.a:ℝ)| *
          (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ))).sum
          = |(t.a:ℝ)| * (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ))
            + (ts.map fun t => |(t.a:ℝ)| *
              (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ))).sum := by
        simp
      constructor
      · rw [hbox1, hderiv, hsum]
        have hre : ((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).1 : ℝ)
            + ((boxN ts N l r true).1 : ℝ)
            - ((t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) * (((t.μ:ℝ) - ξ)/(t.v:ℝ))
              + deriv (F ts) ξ)
            = (((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).1 : ℝ)
                - (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) * (((t.μ:ℝ) - ξ)/(t.v:ℝ)))
              + (((boxN ts N l r true).1 : ℝ) - deriv (F ts) ξ) := by ring
        rw [hre]
        exact le_trans (abs_add_le _ _) (add_le_add hterm1 ih1)
      · rw [hbox2, hderiv, hsum]
        have hre : ((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).2 : ℝ)
            + ((boxN ts N l r true).2 : ℝ)
            - ((t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) * (((t.μ:ℝ) - ξ)/(t.v:ℝ))
              + deriv (F ts) ξ)
            = (((mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v)).2 : ℝ)
                - (t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) * (((t.μ:ℝ) - ξ)/(t.v:ℝ)))
              + (((boxN ts N l r true).2 : ℝ) - deriv (F ts) ξ) := by ring
        rw [hre]
        exact le_trans (abs_add_le _ _) (add_le_add hterm2 ih2)

end SQ6
