module

public import Lemmas.DyadicErrA

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

def bandM (t : Term) (L R : ℚ) : ℝ :=
  max |(L:ℝ) - (t.μ:ℝ)| |(R:ℝ) - (t.μ:ℝ)|

def bandD (t : Term) (L R : ℚ) : ℝ := bandM t L R / (t.v:ℝ)

def bandQ (t : Term) (L R : ℚ) : ℝ := (bandM t L R)^2 / (2*(t.v:ℝ))

def bandErr (t : Term) (L R : ℚ) (N : ℕ) (l r : ℚ) : ℝ :=
  2 * bandD t L R * ((r:ℝ)-(l:ℝ)) + (bandQ t L R)^2/(N:ℝ)

lemma Helper_abs_sub_le_bandM (t : Term) (L R : ℚ) (x : ℝ)
    (hxL : (L:ℝ) ≤ x) (hxR : x ≤ (R:ℝ)) :
    |x - (t.μ:ℝ)| ≤ bandM t L R := by
  unfold bandM
  apply abs_le.mpr
  constructor
  · have h1 : |(L:ℝ) - (t.μ:ℝ)| ≤ max |(L:ℝ) - (t.μ:ℝ)| |(R:ℝ) - (t.μ:ℝ)| := le_max_left _ _
    have h2 := (abs_le.mp h1).1
    linarith
  · have h1 : |(R:ℝ) - (t.μ:ℝ)| ≤ max |(L:ℝ) - (t.μ:ℝ)| |(R:ℝ) - (t.μ:ℝ)| := le_max_right _ _
    have h2 := (abs_le.mp h1).2
    linarith

lemma Helper_sq_le_of_abs_le (x M : ℝ) (h : |x| ≤ M) : x^2 ≤ M^2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

lemma Helper_sq_diff_abs (x y M : ℝ) (hxM : |x| ≤ M) (hyM : |y| ≤ M) :
    |x^2 - y^2| ≤ 2*M*|x - y| := by
  have h : x^2 - y^2 = (x - y)*(x + y) := by ring
  rw [h, abs_mul]
  have hsum : |x + y| ≤ 2*M := by
    calc |x + y| ≤ |x| + |y| := abs_add_le x y
      _ ≤ M + M := add_le_add hxM hyM
      _ = 2*M := by ring
  have hM : 0 ≤ M := le_trans (abs_nonneg x) hxM
  calc |x - y| * |x + y| ≤ |x - y| * (2*M) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 2*M*|x - y| := by ring

lemma Helper_sq_max_ge (A B ξ : ℝ) (hAξ : A ≤ ξ) (hξB : ξ ≤ B) :
    ξ^2 ≤ max (A*A) (B*B) := by
  rcases le_total 0 ξ with h | h
  · have hB0 : 0 ≤ B := le_trans h hξB
    have hsq : ξ*ξ ≤ B*B := mul_le_mul hξB hξB h hB0
    have h1 : ξ^2 = ξ*ξ := by ring
    rw [h1]
    exact le_trans hsq (le_max_right _ _)
  · have hA0 : A ≤ 0 := le_trans hAξ h
    have h1 : 0 ≤ ξ - A := by linarith
    have h2 : ξ + A ≤ 0 := by linarith
    have hprod : (ξ - A)*(ξ + A) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hsq : ξ*ξ ≤ A*A := by nlinarith [hprod]
    have h1' : ξ^2 = ξ*ξ := by ring
    rw [h1']
    exact le_trans hsq (le_max_left _ _)

lemma Helper_sq_max_sub (A B ξ M : ℝ) (hAξ : A ≤ ξ) (hξB : ξ ≤ B)
    (hAM : |A| ≤ M) (hBM : |B| ≤ M) :
    max (A*A) (B*B) - ξ^2 ≤ 2*M*(B-A) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg A) hAM
  have hξM : |ξ| ≤ M := by
    apply abs_le.mpr
    constructor
    · have h2 := (abs_le.mp hAM).1; linarith
    · have h2 := (abs_le.mp hBM).2; linarith
  have absA : |A^2 - ξ^2| ≤ 2*M*(B-A) := by
    have h := Helper_sq_diff_abs ξ A M hξM hAM
    rw [abs_sub_comm] at h
    have h1 : |ξ - A| ≤ B - A := by
      have h0 : 0 ≤ ξ - A := by linarith
      rw [abs_of_nonneg h0]; linarith
    have h2 : 2*M*|ξ - A| ≤ 2*M*(B - A) := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have absB : |B^2 - ξ^2| ≤ 2*M*(B-A) := by
    have h := Helper_sq_diff_abs ξ B M hξM hBM
    rw [abs_sub_comm] at h
    have h1 : |ξ - B| ≤ B - A := by
      have h0 : ξ - B ≤ 0 := by linarith
      rw [abs_of_nonpos h0]; linarith
    have h2 : 2*M*|ξ - B| ≤ 2*M*(B - A) := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hA2 : A^2 - ξ^2 ≤ 2*M*(B-A) := le_trans (le_abs_self _) absA
  have hB2 : B^2 - ξ^2 ≤ 2*M*(B-A) := le_trans (le_abs_self _) absB
  have hAA : A*A = A^2 := by ring
  have hBB : B*B = B^2 := by ring
  rw [hAA, hBB]
  rcases le_total (A^2) (B^2) with h | h
  · rw [max_eq_right h]; exact hB2
  · rw [max_eq_left h]; exact hA2

lemma Helper_cross_corner (A B ξ M : ℝ) (hAξ : A ≤ ξ) (hξB : ξ ≤ B)
    (hAM : |A| ≤ M) (hBM : |B| ≤ M) :
    ξ^2 - A*B ≤ 4*M*(B-A) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg A) hAM
  have hw : 0 ≤ B - A := by linarith
  have hBA2 : B - A ≤ 2*M := by
    have h1 := (abs_le.mp hAM).1
    have h2 := (abs_le.mp hBM).2
    linarith
  have hfac : ξ^2 - A*B = (ξ - A)*(ξ - B) + A*(ξ - B) + B*(ξ - A) := by ring
  rw [hfac]
  have h1 : |ξ - A| ≤ B - A := by
    have h0 : 0 ≤ ξ - A := by linarith
    rw [abs_of_nonneg h0]; linarith
  have h2 : |ξ - B| ≤ B - A := by
    have h0 : ξ - B ≤ 0 := by linarith
    rw [abs_of_nonpos h0]; linarith
  have hP1 : |(ξ - A)*(ξ - B)| ≤ (B - A)^2 := by
    rw [abs_mul]
    calc |ξ - A| * |ξ - B| ≤ (B - A) * (B - A) := mul_le_mul h1 h2 (abs_nonneg _) hw
      _ = (B - A)^2 := by ring
  have hP2 : |A*(ξ - B)| ≤ M*(B - A) := by
    rw [abs_mul]
    exact mul_le_mul hAM h2 (abs_nonneg _) hM
  have hP3 : |B*(ξ - A)| ≤ M*(B - A) := by
    rw [abs_mul]
    exact mul_le_mul hBM h1 (abs_nonneg _) hM
  have hw2 : (B - A)^2 ≤ 2*M*(B - A) := by nlinarith
  have e1 : (ξ - A)*(ξ - B) ≤ (B - A)^2 := le_trans (le_abs_self _) hP1
  have e2 : A*(ξ - B) ≤ M*(B - A) := le_trans (le_abs_self _) hP2
  have e3 : B*(ξ - A) ≤ M*(B - A) := le_trans (le_abs_self _) hP3
  linarith

lemma Helper_sq_le_of_cross (A B ξ M : ℝ) (hAξ : A ≤ ξ) (hξB : ξ ≤ B)
    (hAM : |A| ≤ M) (hBM : |B| ≤ M) (hAB : A*B ≤ 0) :
    ξ^2 ≤ 4*M*(B-A) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg A) hAM
  have hA0 : A ≤ 0 := by
    by_contra hc
    have hc' : 0 < A := lt_of_not_ge hc
    have hB1 : 0 < B := lt_of_lt_of_le hc' (le_trans hAξ hξB)
    have h3 := mul_pos hc' hB1
    linarith
  have hB0 : 0 ≤ B := by
    by_contra hc
    have hc' : B < 0 := lt_of_not_ge hc
    have hA1 : A < 0 := lt_of_le_of_lt (le_trans hAξ hξB) hc'
    have h3 := mul_pos_of_neg_of_neg hA1 hc'
    linarith
  have hBA : 0 ≤ B - A := by linarith
  have hBA2 : B - A ≤ 2*M := by
    have h1 := (abs_le.mp hAM).1
    have h2 := (abs_le.mp hBM).2
    linarith
  have hξle : |ξ| ≤ B - A := by
    rcases le_total ξ 0 with h | h
    · rw [abs_of_nonpos h]; linarith
    · rw [abs_of_nonneg h]; linarith
  have h1 : ξ^2 ≤ (B - A)^2 := by
    rw [← sq_abs ξ]
    exact pow_le_pow_left₀ (abs_nonneg ξ) hξle 2
  have h2 : (B - A)^2 ≤ 2*M*(B - A) := by nlinarith
  have h3 : 2*M*(B - A) ≤ 4*M*(B - A) := by nlinarith
  linarith

lemma Helper_sq_lo_sub (A B ξ M : ℝ) (hAξ : A ≤ ξ) (hξB : ξ ≤ B)
    (hAM : |A| ≤ M) (hBM : |B| ≤ M) :
    ξ^2 - max 0 (min (min (A*A) (A*B)) (min (B*A) (B*B))) ≤ 4*M*(B-A) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg A) hAM
  have hw : 0 ≤ B - A := by linarith
  have hξM : |ξ| ≤ M := by
    apply abs_le.mpr
    constructor
    · have h2 := (abs_le.mp hAM).1; linarith
    · have h2 := (abs_le.mp hBM).2; linarith
  have cA : ξ^2 - A*A ≤ 4*M*(B-A) := by
    have h := Helper_sq_diff_abs ξ A M hξM hAM
    have h1 : |ξ - A| ≤ B - A := by
      have h0 : 0 ≤ ξ - A := by linarith
      rw [abs_of_nonneg h0]; linarith
    have hA2 : A*A = A^2 := by ring
    have hle : |ξ^2 - A^2| ≤ 2*M*(B-A) := by
      have h2 : 2*M*|ξ - A| ≤ 2*M*(B-A) := mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hle2 : ξ^2 - A^2 ≤ 2*M*(B-A) := le_trans (le_abs_self _) hle
    have h3 : 2*M*(B-A) ≤ 4*M*(B-A) := by nlinarith
    linarith
  have cB : ξ^2 - B*B ≤ 4*M*(B-A) := by
    have h := Helper_sq_diff_abs ξ B M hξM hBM
    have h1 : |ξ - B| ≤ B - A := by
      have h0 : ξ - B ≤ 0 := by linarith
      rw [abs_of_nonpos h0]; linarith
    have hB2 : B*B = B^2 := by ring
    have hle : |ξ^2 - B^2| ≤ 2*M*(B-A) := by
      have h2 : 2*M*|ξ - B| ≤ 2*M*(B-A) := mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hle2 : ξ^2 - B^2 ≤ 2*M*(B-A) := le_trans (le_abs_self _) hle
    have h3 : 2*M*(B-A) ≤ 4*M*(B-A) := by nlinarith
    linarith
  have cAB : ξ^2 - A*B ≤ 4*M*(B-A) := Helper_cross_corner A B ξ M hAξ hξB hAM hBM
  have cBA : ξ^2 - B*A ≤ 4*M*(B-A) := by
    have hba : B*A = A*B := by ring
    rw [hba]; exact cAB
  have hcA : ξ^2 - 4*M*(B-A) ≤ A*A := by linarith
  have hcAB : ξ^2 - 4*M*(B-A) ≤ A*B := by linarith
  have hcBA : ξ^2 - 4*M*(B-A) ≤ B*A := by linarith
  have hcB : ξ^2 - 4*M*(B-A) ≤ B*B := by linarith
  have hsge : ξ^2 - 4*M*(B-A) ≤ min (min (A*A) (A*B)) (min (B*A) (B*B)) :=
    le_min (le_min hcA hcAB) (le_min hcBA hcB)
  rcases le_total 0 (A*B) with hAB | hAB
  · have h0a : 0 ≤ A*A := mul_self_nonneg A
    have h0b : 0 ≤ B*B := mul_self_nonneg B
    have h0ab : 0 ≤ B*A := by rw [show B*A = A*B by ring]; exact hAB
    have hs0 : 0 ≤ min (min (A*A) (A*B)) (min (B*A) (B*B)) :=
      le_min (le_min h0a hAB) (le_min h0ab h0b)
    rw [max_eq_right hs0]
    linarith
  · have hsle : min (min (A*A) (A*B)) (min (B*A) (B*B)) ≤ 0 := by
      have h1 : min (min (A*A) (A*B)) (min (B*A) (B*B)) ≤ min (A*A) (A*B) := min_le_left _ _
      have h2 : min (A*A) (A*B) ≤ A*B := min_le_right _ _
      linarith
    rw [max_eq_left hsle]
    have hx := Helper_sq_le_of_cross A B ξ M hAξ hξB hAM hBM hAB
    linarith

lemma Helper_mul_self_cast_fst (a b : ℚ) :
    ((mul (a, b) (a, b)).1 : ℝ) =
      min (min ((a:ℝ)*((a:ℝ))) ((a:ℝ)*((b:ℝ)))) (min ((b:ℝ)*((a:ℝ))) ((b:ℝ)*((b:ℝ)))) := by
  unfold mul
  dsimp only
  simp only [Rat.cast_min, Rat.cast_mul]

lemma Helper_mul_self_cast_snd (a b : ℚ) :
    ((mul (a, b) (a, b)).2 : ℝ) =
      max (max ((a:ℝ)*((a:ℝ))) ((a:ℝ)*((b:ℝ)))) (max ((b:ℝ)*((a:ℝ))) ((b:ℝ)*((b:ℝ)))) := by
  unfold mul
  dsimp only
  simp only [Rat.cast_max, Rat.cast_mul]

lemma Helper_mul_self_snd_real (A B : ℝ) :
    max (max (A*A) (A*B)) (max (B*A) (B*B)) = max (A*A) (B*B) := by
  have hab : A*B ≤ max (A*A) (B*B) := by
    have h1 : 0 ≤ (A - B)^2 := sq_nonneg _
    have h2 : A*B ≤ (A^2 + B^2)/2 := by nlinarith
    have h3 : (A^2 + B^2)/2 ≤ max (A^2) (B^2) := by
      rcases le_total (A^2) (B^2) with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have hAA : A^2 = A*A := by ring
    have hBB : B^2 = B*B := by ring
    rw [hAA, hBB] at h3
    linarith
  have hba : B*A = A*B := by ring
  rw [hba]
  apply le_antisymm
  · apply max_le
    · apply max_le
      · exact le_max_left _ _
      · exact hab
    · apply max_le
      · exact hab
      · exact le_max_right _ _
  · apply max_le
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma Helper_kerQ_le_bandQ (t : Term) (L R l r : ℚ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r) (hv : 0 < (t.v:ℝ)) :
    kerQ t l r ≤ bandQ t L R := by
  have hlrR : (l:ℝ) ≤ (R:ℝ) := le_trans (by exact_mod_cast hlr) hrR
  have hrL : (L:ℝ) ≤ (r:ℝ) := le_trans hlL (by exact_mod_cast hlr)
  have hA := Helper_abs_sub_le_bandM t L R (l:ℝ) hlL hlrR
  have hB := Helper_abs_sub_le_bandM t L R (r:ℝ) hrL hrR
  have h2 : ((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2 : ℝ) ≤ (bandM t L R)^2 := by
    have hc := Helper_mul_self_cast_snd (l - t.μ) (r - t.μ)
    push_cast at hc
    rw [hc, Helper_mul_self_snd_real]
    apply max_le
    · have h3 := Helper_sq_le_of_abs_le ((l:ℝ) - (t.μ:ℝ)) (bandM t L R) hA
      have h4 : ((l:ℝ) - (t.μ:ℝ))*((l:ℝ) - (t.μ:ℝ)) = ((l:ℝ) - (t.μ:ℝ))^2 := by ring
      rw [h4]; exact h3
    · have h3 := Helper_sq_le_of_abs_le ((r:ℝ) - (t.μ:ℝ)) (bandM t L R) hB
      have h4 : ((r:ℝ) - (t.μ:ℝ))*((r:ℝ) - (t.μ:ℝ)) = ((r:ℝ) - (t.μ:ℝ))^2 := by ring
      rw [h4]; exact h3
  unfold kerQ bandQ
  exact div_le_div_of_nonneg_right h2 (by linarith : 0 ≤ 2*(t.v:ℝ))

lemma Helper_kerQ_sub_le (t : Term) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ)) (hv : 0 < (t.v:ℝ)) :
    kerQ t l r - (ξ - (t.μ:ℝ))^2/(2*(t.v:ℝ)) ≤ bandD t L R * ((r:ℝ) - (l:ℝ)) := by
  have hv2 : (0:ℝ) < 2*(t.v:ℝ) := by linarith
  have hlrR : (l:ℝ) ≤ (R:ℝ) := le_trans (by exact_mod_cast hlr) hrR
  have hrL : (L:ℝ) ≤ (r:ℝ) := le_trans hlL (by exact_mod_cast hlr)
  have hA := Helper_abs_sub_le_bandM t L R (l:ℝ) hlL hlrR
  have hB := Helper_abs_sub_le_bandM t L R (r:ℝ) hrL hrR
  have hup := Helper_sq_max_sub ((l:ℝ) - (t.μ:ℝ)) ((r:ℝ) - (t.μ:ℝ)) (ξ - (t.μ:ℝ)) (bandM t L R)
    (by linarith) (by linarith) hA hB
  have hnum : ((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2 : ℝ) - (ξ - (t.μ:ℝ))^2
      ≤ 2*bandM t L R * ((r:ℝ) - (l:ℝ)) := by
    have hc := Helper_mul_self_cast_snd (l - t.μ) (r - t.μ)
    push_cast at hc
    rw [hc, Helper_mul_self_snd_real]
    have hBsubA : ((r:ℝ) - (t.μ:ℝ)) - ((l:ℝ) - (t.μ:ℝ)) = (r:ℝ) - (l:ℝ) := by ring
    rw [← hBsubA]
    exact hup
  have hsplit : kerQ t l r - (ξ - (t.μ:ℝ))^2/(2*(t.v:ℝ))
      = (((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2 : ℝ) - (ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ)) := by
    unfold kerQ
    ring_nf
  rw [hsplit]
  refine le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hv2)) ?_
  unfold bandD
  field_simp
  linarith

lemma Helper_kerP_sub_le (t : Term) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ)) (hv : 0 < (t.v:ℝ)) :
    (ξ - (t.μ:ℝ))^2/(2*(t.v:ℝ)) - kerP t l r ≤ 2 * bandD t L R * ((r:ℝ) - (l:ℝ)) := by
  have hv2 : (0:ℝ) < 2*(t.v:ℝ) := by linarith
  have hlrR : (l:ℝ) ≤ (R:ℝ) := le_trans (by exact_mod_cast hlr) hrR
  have hrL : (L:ℝ) ≤ (r:ℝ) := le_trans hlL (by exact_mod_cast hlr)
  have hA := Helper_abs_sub_le_bandM t L R (l:ℝ) hlL hlrR
  have hB := Helper_abs_sub_le_bandM t L R (r:ℝ) hrL hrR
  have hlo := Helper_sq_lo_sub ((l:ℝ) - (t.μ:ℝ)) ((r:ℝ) - (t.μ:ℝ)) (ξ - (t.μ:ℝ)) (bandM t L R)
    (by linarith) (by linarith) hA hB
  have hnum : (ξ - (t.μ:ℝ))^2 - max 0 ((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 : ℝ)
      ≤ 4*bandM t L R * ((r:ℝ) - (l:ℝ)) := by
    have hc := Helper_mul_self_cast_fst (l - t.μ) (r - t.μ)
    push_cast at hc
    rw [hc]
    have hBsubA : ((r:ℝ) - (t.μ:ℝ)) - ((l:ℝ) - (t.μ:ℝ)) = (r:ℝ) - (l:ℝ) := by ring
    rw [← hBsubA]
    exact hlo
  have hsplit : (ξ - (t.μ:ℝ))^2/(2*(t.v:ℝ)) - kerP t l r
      = ((ξ - (t.μ:ℝ))^2 - max 0 ((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 : ℝ))/(2*(t.v:ℝ)) := by
    unfold kerP
    ring_nf
  rw [hsplit]
  refine le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hv2)) ?_
  unfold bandD
  field_simp
  linarith

lemma Helper_kerN_err_band (t : Term) (N : ℕ) (hN : 0 < N) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ)) (hv : 0 < (t.v:ℝ)) :
    ((kerN t N l r).1 : ℝ) ≤ Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) ∧
    Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) ≤ ((kerN t N l r).2 : ℝ) ∧
    ((kerN t N l r).2 : ℝ) - Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) ≤ bandErr t L R N l r ∧
    Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) - ((kerN t N l r).1 : ℝ) ≤ bandErr t L R N l r := by
  have hv2 : (0:ℝ) < 2*(t.v:ℝ) := by linarith
  have hlrR : (l:ℝ) ≤ (R:ℝ) := le_trans (by exact_mod_cast hlr) hrR
  have hrL : (L:ℝ) ≤ (r:ℝ) := le_trans hlL (by exact_mod_cast hlr)
  have hM0 : 0 ≤ bandM t L R := le_trans (abs_nonneg ((L:ℝ) - (t.μ:ℝ))) (le_max_left _ _)
  set s : ℝ := (ξ - (t.μ:ℝ))^2 / (2*(t.v:ℝ)) with hsdef
  have hs0 : 0 ≤ s := div_nonneg (sq_nonneg _) (le_of_lt hv2)
  have hse : Real.exp (-s) = Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))) := by
    rw [hsdef]
    congr 1
    rw [neg_div]
  have hsQ : s ≤ kerQ t l r := by
    unfold kerQ
    apply div_le_div_of_nonneg_right _ (le_of_lt hv2)
    have hc := Helper_mul_self_cast_snd (l - t.μ) (r - t.μ)
    push_cast at hc
    rw [hc, Helper_mul_self_snd_real]
    exact Helper_sq_max_ge ((l:ℝ) - (t.μ:ℝ)) ((r:ℝ) - (t.μ:ℝ)) (ξ - (t.μ:ℝ)) (by linarith) (by linarith)
  have hsP : kerP t l r ≤ s := by
    unfold kerP
    apply div_le_div_of_nonneg_right _ (le_of_lt hv2)
    have hd : Inside (l - t.μ, r - t.μ) (ξ - (t.μ:ℝ)) := by
      unfold Inside
      simp only [Rat.cast_sub]
      constructor <;> linarith
    have hsq := Helper_square_sound (l - t.μ, r - t.μ) (ξ - (t.μ:ℝ)) hd
    apply max_le (sq_nonneg _)
    have h2 : (ξ - (t.μ:ℝ)) * (ξ - (t.μ:ℝ)) = (ξ - (t.μ:ℝ))^2 := by ring
    have h3 : ((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 : ℝ) ≤ (ξ - (t.μ:ℝ))^2 := by
      linarith [hsq.1, h2]
    exact h3
  have hP0 : 0 ≤ kerP t l r := div_nonneg (le_max_left _ _) (le_of_lt hv2)
  have hQ0 : 0 ≤ kerQ t l r := le_trans hs0 hsQ
  have hPQ : kerP t l r ≤ kerQ t l r := le_trans hsP hsQ
  have hQb : kerQ t l r ≤ bandQ t L R := Helper_kerQ_le_bandQ t L R l r hlL hrR hlr hv
  have hQ2 : (kerP t l r)^2 ≤ (bandQ t L R)^2 :=
    pow_le_pow_left₀ hP0 (le_trans hPQ hQb) 2
  have hQ2' : (kerQ t l r)^2 ≤ (bandQ t L R)^2 :=
    pow_le_pow_left₀ hQ0 hQb 2
  have hNpos : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hc1, hc2⟩ := Helper_kerN_cast t N l r
  obtain ⟨hs1, hs2, _, _⟩ := Helper_kerN_err t N hN l r ξ hv (Set.mem_Icc.mpr ⟨hξl, hξr⟩)
  have hband : bandErr t L R N l r = 2 * bandD t L R * ((r:ℝ)-(l:ℝ)) + (bandQ t L R)^2/(N:ℝ) := rfl
  refine ⟨hs1, hs2, ?_, ?_⟩
  · rw [hc2]
    obtain ⟨_, _, hpC, _⟩ := Helper_pow_err N hN (kerP t l r) hP0
    have hlip : Real.exp (-(kerP t l r)) - Real.exp (-s) ≤ s - kerP t l r := by
      have h := (abs_le.mp (Helper_exp_neg_lip (kerP t l r) s hP0 hs0)).2
      have h3 : |kerP t l r - s| = s - kerP t l r := by rw [abs_of_nonpos (by linarith)]; ring
      linarith
    have hsplit : 1/(1 + kerP t l r/(N:ℝ))^N - Real.exp (-s)
        = (1/(1 + kerP t l r/(N:ℝ))^N - Real.exp (-(kerP t l r)))
          + (Real.exp (-(kerP t l r)) - Real.exp (-s)) := by ring
    have hPe : s - kerP t l r ≤ 2 * bandD t L R * ((r:ℝ)-(l:ℝ)) := by
      have h := Helper_kerP_sub_le t L R l r ξ hlL hrR hlr hξl hξr hv
      rwa [← hsdef] at h
    have hQe : (kerP t l r)^2/(N:ℝ) ≤ (bandQ t L R)^2/(N:ℝ) :=
      div_le_div_of_nonneg_right hQ2 (le_of_lt hNpos)
    rw [hband, ← hse]
    rw [hsplit]
    linarith
  · rw [hc1]
    obtain ⟨_, _, _, hqD⟩ := Helper_pow_err N hN (kerQ t l r) hQ0
    have hlip : Real.exp (-s) - Real.exp (-(kerQ t l r)) ≤ kerQ t l r - s := by
      have h := (abs_le.mp (Helper_exp_neg_lip s (kerQ t l r) hs0 hQ0)).2
      have h3 : |s - kerQ t l r| = kerQ t l r - s := by rw [abs_of_nonpos (by linarith)]; ring
      linarith
    have hsplit : Real.exp (-s) - (max 0 (1 - kerQ t l r/(N:ℝ)))^N
        = (Real.exp (-s) - Real.exp (-(kerQ t l r)))
          + (Real.exp (-(kerQ t l r)) - (max 0 (1 - kerQ t l r/(N:ℝ)))^N) := by ring
    have hQe : kerQ t l r - s ≤ bandD t L R * ((r:ℝ)-(l:ℝ)) := by
      have h := Helper_kerQ_sub_le t L R l r ξ hlL hrR hlr hξl hξr hv
      rwa [← hsdef] at h
    have hQe2 : (kerQ t l r)^2/(N:ℝ) ≤ (bandQ t L R)^2/(N:ℝ) :=
      div_le_div_of_nonneg_right hQ2' (le_of_lt hNpos)
    have hDw : bandD t L R * ((r:ℝ)-(l:ℝ)) ≤ 2 * bandD t L R * ((r:ℝ)-(l:ℝ)) := by
      have hD0 : 0 ≤ bandD t L R := div_nonneg hM0 (le_of_lt hv)
      have hw0 : 0 ≤ (r:ℝ)-(l:ℝ) := by
        have h2 : (l:ℝ) ≤ (r:ℝ) := by exact_mod_cast hlr
        linarith
      nlinarith [mul_nonneg hD0 hw0]
    rw [hband, ← hse]
    rw [hsplit]
    linarith

end SQ6
