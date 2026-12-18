module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_mul_sound (u w : Box) (x y : ℝ) (hx : Inside u x) (hy : Inside w y) :
    Inside (mul u w) (x * y) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hw1, hw2⟩ := hy
  unfold Inside mul
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  constructor
  · rcases le_total (0:ℝ) y with hy0 | hy0
    · have hxy : (u.1 : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
      have hle1 : min (min ((u.1:ℝ) * (w.1:ℝ)) ((u.1:ℝ) * (w.2:ℝ)))
          (min ((u.2:ℝ) * (w.1:ℝ)) ((u.2:ℝ) * (w.2:ℝ))) ≤
          min ((u.1:ℝ) * (w.1:ℝ)) ((u.1:ℝ) * (w.2:ℝ)) := min_le_left _ _
      refine le_trans hle1 (le_trans ?_ hxy)
      rcases le_total (0:ℝ) (u.1 : ℝ) with ha | ha
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hw1 ha)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hw2 ha)
    · have hxy : (u.2 : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy0
      have hle2 : min (min ((u.1:ℝ) * (w.1:ℝ)) ((u.1:ℝ) * (w.2:ℝ)))
          (min ((u.2:ℝ) * (w.1:ℝ)) ((u.2:ℝ) * (w.2:ℝ))) ≤
          min ((u.2:ℝ) * (w.1:ℝ)) ((u.2:ℝ) * (w.2:ℝ)) := min_le_right _ _
      refine le_trans hle2 (le_trans ?_ hxy)
      rcases le_total (0:ℝ) (u.2 : ℝ) with ha | ha
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hw1 ha)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hw2 ha)
  · rcases le_total (0:ℝ) y with hy0 | hy0
    · have hxy : x * y ≤ (u.2 : ℝ) * y := mul_le_mul_of_nonneg_right hx2 hy0
      have hmax2 : max ((u.2:ℝ) * (w.1:ℝ)) ((u.2:ℝ) * (w.2:ℝ)) ≤
          max (max ((u.1:ℝ) * (w.1:ℝ)) ((u.1:ℝ) * (w.2:ℝ)))
              (max ((u.2:ℝ) * (w.1:ℝ)) ((u.2:ℝ) * (w.2:ℝ))) := le_max_right _ _
      refine le_trans hxy (le_trans ?_ hmax2)
      rcases le_total (0:ℝ) (u.2 : ℝ) with ha | ha
      · exact le_trans (mul_le_mul_of_nonneg_left hw2 ha) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hw1 ha) (le_max_left _ _)
    · have hxy : x * y ≤ (u.1 : ℝ) * y := mul_le_mul_of_nonpos_right hx1 hy0
      have hmax1 : max ((u.1:ℝ) * (w.1:ℝ)) ((u.1:ℝ) * (w.2:ℝ)) ≤
          max (max ((u.1:ℝ) * (w.1:ℝ)) ((u.1:ℝ) * (w.2:ℝ)))
              (max ((u.2:ℝ) * (w.1:ℝ)) ((u.2:ℝ) * (w.2:ℝ))) := le_max_left _ _
      refine le_trans hxy (le_trans ?_ hmax1)
      rcases le_total (0:ℝ) (u.1 : ℝ) with ha | ha
      · exact le_trans (mul_le_mul_of_nonneg_left hw2 ha) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hw1 ha) (le_max_left _ _)

lemma Helper_square_sound (d : Box) (y : ℝ) (h : Inside d y) :
    Inside (mul d d) (y * y) := Helper_mul_sound d d y y h h

lemma Helper_add_sound (u w : Box) (x y : ℝ) (hx : Inside u x) (hy : Inside w y) :
    Inside (u.1 + w.1, u.2 + w.2) (x + y) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hw1, hw2⟩ := hy
  unfold Inside
  simp only [Rat.cast_add]
  constructor <;> linarith

lemma Helper_exp_sandwich (N : ℕ) (hN : 0 < N) (p S q : ℝ)
    (hp0 : 0 ≤ p) (hpS : p ≤ S) (hSq : S ≤ q) :
    (max 0 (1 - q / (N:ℝ))) ^ N ≤ Real.exp (-S) ∧
    Real.exp (-S) ≤ 1 / (1 + p / (N:ℝ)) ^ N := by
  have hNpos : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
  have hSnonneg : 0 ≤ S := le_trans hp0 hpS
  constructor
  · by_cases hqN : 0 ≤ 1 - q / (N:ℝ)
    · have hbase_le : 1 - q/(N:ℝ) ≤ 1 - S/(N:ℝ) := by
        have hdiv : S/(N:ℝ) ≤ q/(N:ℝ) := div_le_div_of_nonneg_right hSq (le_of_lt hNpos)
        linarith
      have hSdiv_nonneg : 0 ≤ S/(N:ℝ) := div_nonneg hSnonneg (le_of_lt hNpos)
      have hexp : 1 - S/(N:ℝ) ≤ Real.exp (-(S/(N:ℝ))) := by
        have := Real.add_one_le_exp (-(S/(N:ℝ)))
        linarith
      have hbase_exp : 1 - q/(N:ℝ) ≤ Real.exp (-(S/(N:ℝ))) := le_trans hbase_le hexp
      have hpow := pow_le_pow_left₀ hqN hbase_exp N
      have hexppow : Real.exp (-(S/(N:ℝ))) ^ N = Real.exp (-S) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      rw [hexppow] at hpow
      rw [max_eq_right hqN]
      exact hpow
    · have hneg : 1 - q/(N:ℝ) < 0 := lt_of_not_ge hqN
      rw [max_eq_left (le_of_lt hneg)]
      rw [zero_pow (Nat.ne_of_gt hN)]
      exact le_of_lt (Real.exp_pos _)
  · have h1 : 1 + p/(N:ℝ) ≤ 1 + S/(N:ℝ) := by
      have hdiv : p/(N:ℝ) ≤ S/(N:ℝ) := div_le_div_of_nonneg_right hpS (le_of_lt hNpos)
      linarith
    have hpdiv_nonneg : 0 ≤ p/(N:ℝ) := div_nonneg hp0 (le_of_lt hNpos)
    have hp1pos : 0 < 1 + p/(N:ℝ) := by linarith
    have h2 : 1 + S/(N:ℝ) ≤ Real.exp (S/(N:ℝ)) := by
      have := Real.add_one_le_exp (S/(N:ℝ))
      linarith
    have h3 : 1 + p/(N:ℝ) ≤ Real.exp (S/(N:ℝ)) := le_trans h1 h2
    have hpow := pow_le_pow_left₀ (le_of_lt hp1pos) h3 N
    have hexppow : Real.exp (S/(N:ℝ)) ^ N = Real.exp S := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [hexppow] at hpow
    have hpospow : 0 < (1 + p/(N:ℝ))^N := pow_pos hp1pos N
    have hl := one_div_le_one_div_of_le hpospow hpow
    rw [Real.exp_neg]
    simpa [one_div] using hl

lemma Helper_max_zero_div (a c : ℝ) (hc : 0 < c) :
    max 0 a / c = max 0 (a / c) := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha, max_eq_right (div_nonneg ha (le_of_lt hc))]
  · rw [max_eq_left ha, max_eq_left (div_nonpos_of_nonpos_of_nonneg ha (le_of_lt hc))]
    simp

lemma Helper_ker_sound (t : Term) (N : ℕ) (hN : 0 < N) (l r : ℚ) (ξ : ℝ)
    (hv : 0 < (t.v : ℝ))
    (hξ : ξ ∈ Set.Icc (l : ℝ) (r : ℝ)) :
    Inside (kerN t N l r)
      (Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ)))) := by
  have hcpos : (0:ℝ) < ((2 * t.v : ℚ) : ℝ) := by
    push_cast
    linarith
  have hden : ((2 * t.v : ℚ) : ℝ) = 2 * (t.v : ℝ) := by
    push_cast
    ring
  have hc2 : (0:ℝ) < 2 * (t.v:ℝ) := by linarith
  have hd : Inside (l - t.μ, r - t.μ) (ξ - (t.μ:ℝ)) := by
    unfold Inside
    simp only [Rat.cast_sub]
    constructor <;> linarith [hξ.1, hξ.2]
  have hsq : Inside (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ))
      ((ξ - (t.μ:ℝ)) * (ξ - (t.μ:ℝ))) := Helper_square_sound _ _ hd
  have hsq2 : Inside (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ))
      ((ξ - (t.μ:ℝ))^2) := by
    simpa [pow_two] using hsq
  obtain ⟨hs1, hs2⟩ := hsq2
  have hS0 : 0 ≤ ((ξ - (t.μ:ℝ))^2) / ((2 * t.v : ℚ) : ℝ) :=
    div_nonneg (sq_nonneg _) (le_of_lt hcpos)
  have hp_cast : ((((max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1) / (2 * t.v) : ℚ) : ℝ))
      = max 0 (((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1 : ℝ) / ((2 * t.v : ℚ) : ℝ)) := by
    push_cast
    exact Helper_max_zero_div _ _ hc2
  have hq_cast : ((((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2) / (2 * t.v) : ℚ) : ℝ)
      = (((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2 : ℝ) / ((2 * t.v : ℚ) : ℝ)) := by
    push_cast
    rfl
  have hp0 : 0 ≤ ((((max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1) / (2 * t.v) : ℚ) : ℝ)) := by
    rw [hp_cast]
    exact le_max_left _ _
  have hpS : ((((max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1) / (2 * t.v) : ℚ) : ℝ))
      ≤ ((ξ - (t.μ:ℝ))^2) / ((2 * t.v : ℚ) : ℝ) := by
    rw [hp_cast]
    apply max_le
    · exact hS0
    · exact div_le_div_of_nonneg_right hs1 (le_of_lt hcpos)
  have hSq : ((ξ - (t.μ:ℝ))^2) / ((2 * t.v : ℚ) : ℝ)
      ≤ ((((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2) / (2 * t.v) : ℚ) : ℝ) := by
    rw [hq_cast]
    exact div_le_div_of_nonneg_right hs2 (le_of_lt hcpos)
  have hmain := Helper_exp_sandwich N hN
    ((((max 0 (mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).1) / (2 * t.v) : ℚ) : ℝ))
    (((ξ - (t.μ:ℝ))^2) / ((2 * t.v : ℚ) : ℝ))
    ((((mul (l - t.μ, r - t.μ) (l - t.μ, r - t.μ)).2) / (2 * t.v) : ℚ) : ℝ)
    hp0 hpS hSq
  obtain ⟨hlow, hup⟩ := hmain
  have harg : -((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ)) = -(((ξ - (t.μ:ℝ))^2) / ((2 * t.v : ℚ) : ℝ)) := by
    rw [hden, neg_div]
  rw [harg]
  unfold kerN
  dsimp only
  unfold Inside
  constructor
  · push_cast
    push_cast at hlow
    exact hlow
  · push_cast
    push_cast at hup
    exact hup

lemma Helper_term_box (t : Term) (N : ℕ) (hN : 0 < N) (l r : ℚ) (ξ : ℝ)
    (hv : 0 < (t.v : ℝ)) (hξ : ξ ∈ Set.Icc (l:ℝ) (r:ℝ)) :
    Inside (mul (pt t.a) (kerN t N l r))
      ((t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ)))) := by
  have hpt : Inside (pt t.a) (t.a:ℝ) := by
    unfold Inside pt
    constructor <;> simp
  exact Helper_mul_sound (pt t.a) (kerN t N l r) (t.a:ℝ)
    (Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ)))) hpt
    (Helper_ker_sound t N hN l r ξ hv hξ)

lemma Helper_slope_inside (t : Term) (l r : ℚ) (ξ : ℝ)
    (hv : 0 < (t.v : ℝ)) (hξ : ξ ∈ Set.Icc (l:ℝ) (r:ℝ)) :
    Inside ((t.μ - r)/t.v, (t.μ - l)/t.v) (((t.μ:ℝ) - ξ)/(t.v:ℝ)) := by
  unfold Inside
  simp only [Rat.cast_div, Rat.cast_sub]
  constructor
  · apply div_le_div_of_nonneg_right _ (le_of_lt hv)
    linarith [hξ.2]
  · apply div_le_div_of_nonneg_right _ (le_of_lt hv)
    linarith [hξ.1]

def termValue (t : Term) (x : ℝ) : ℝ :=
  (t.a : ℝ) * Real.exp (-((x - (t.μ : ℝ))^2) / (2 * (t.v : ℝ)))

def termDeriv (t : Term) (x : ℝ) : ℝ :=
  (t.a : ℝ) * Real.exp (-((x - (t.μ : ℝ))^2) / (2 * (t.v : ℝ))) *
    (((t.μ : ℝ) - x) / (t.v : ℝ))

lemma Helper_term_hasDerivAt (t : Term) (x : ℝ) (hv : 0 < (t.v : ℝ)) :
    HasDerivAt (fun y : ℝ => termValue t y) (termDeriv t x) x := by
  unfold termValue termDeriv
  have hvne : (t.v : ℝ) ≠ 0 := ne_of_gt hv
  have hμ : HasDerivAt (fun y : ℝ => y - (t.μ : ℝ)) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (t.μ : ℝ)
  have hsq : HasDerivAt (fun y : ℝ => (y - (t.μ : ℝ))^2) (2 * (x - (t.μ : ℝ))) x := by
    have h := hμ.pow 2
    have hfun : ((fun y : ℝ => y - (t.μ : ℝ)) ^ 2) = (fun y : ℝ => (y - (t.μ : ℝ))^2) := by
      funext y
      simp [pow_two]
    rw [hfun] at h
    simpa using h
  have hneg : HasDerivAt (fun y : ℝ => -((y - (t.μ : ℝ))^2)) (-(2 * (x - (t.μ : ℝ)))) x := hsq.neg
  have hdiv : HasDerivAt (fun y : ℝ => -((y - (t.μ : ℝ))^2) / (2 * (t.v : ℝ)))
      (-(2 * (x - (t.μ : ℝ))) / (2 * (t.v : ℝ))) x := hneg.div_const (2 * (t.v : ℝ))
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-((y - (t.μ : ℝ))^2) / (2 * (t.v : ℝ))))
      (Real.exp (-((x - (t.μ : ℝ))^2) / (2 * (t.v : ℝ))) *
        (-(2 * (x - (t.μ : ℝ))) / (2 * (t.v : ℝ)))) x :=
    (Real.hasDerivAt_exp _).comp x hdiv
  have hmul := hexp.const_mul (t.a : ℝ)
  convert hmul using 1
  have hdv : (-(2 * (x - (t.μ : ℝ))) / (2 * (t.v : ℝ))) = ((t.μ : ℝ) - x) / (t.v : ℝ) := by
    field_simp
    ring
  rw [hdv]
  ring

lemma Helper_valid_pos (B : List Term) (hv : valid B = true) :
    ∀ t ∈ B, 0 < (t.v : ℝ) := by
  intro t ht
  unfold valid at hv
  have h := (List.all_eq_true.mp hv) t ht
  have hq : 0 < t.v := of_decide_eq_true h
  exact_mod_cast hq

lemma Helper_F_hasDerivAt (B : List Term) (x : ℝ)
    (hpos : ∀ t ∈ B, 0 < (t.v : ℝ)) :
    HasDerivAt (fun y : ℝ => F B y) ((B.map fun t => termDeriv t x).sum) x := by
  induction B with
  | nil =>
      simpa [F] using hasDerivAt_const x (0:ℝ)
  | cons t ts ih =>
      have hvt : 0 < (t.v:ℝ) := hpos t (by simp)
      have hpos_ts : ∀ s ∈ ts, 0 < (s.v:ℝ) := fun s hs => hpos s (by simp [hs])
      have ht := Helper_term_hasDerivAt t x hvt
      have hts := ih hpos_ts
      have hadd := ht.add hts
      convert hadd using 1
      · ext y
        simp [F, termValue, List.map_cons, List.sum_cons]
      · simp [List.map_cons, List.sum_cons]

lemma Helper_F_deriv (B : List Term) (x : ℝ)
    (hpos : ∀ t ∈ B, 0 < (t.v : ℝ)) :
    deriv (F B) x = ((B.map fun t => termDeriv t x).sum) := by
  have h := Helper_F_hasDerivAt B x hpos
  simpa using h.deriv

lemma Helper_list_value (B : List Term) (N : ℕ) (hN : 0 < N) (l r : ℚ) (ξ : ℝ)
    (hv : valid B = true) (hξ : ξ ∈ Set.Icc (l:ℝ) (r:ℝ)) :
    Inside ((B.map fun t => mul (pt t.a) (kerN t N l r)).foldr
      (fun u w => (u.1 + w.1, u.2 + w.2)) (0,0)) (F B ξ) := by
  induction B with
  | nil =>
      simp [F, Inside]
  | cons t ts ih =>
      have hvt : 0 < (t.v:ℝ) := Helper_valid_pos (t::ts) hv t (by simp)
      have hvts : valid ts = true := by
        unfold valid at hv ⊢
        rw [List.all_eq_true] at hv ⊢
        intro s hs
        exact hv s (by simp [hs])
      have ih' := ih hvts
      have htbox := Helper_term_box t N hN l r ξ hvt hξ
      have hadd := Helper_add_sound (mul (pt t.a) (kerN t N l r))
        ((ts.map (fun t => mul (pt t.a) (kerN t N l r))).foldr
          (fun u w => (u.1 + w.1, u.2 + w.2)) (0,0))
        ((t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))))
        (F ts ξ) htbox ih'
      simpa [F, termValue, List.map_cons, List.foldr_cons, List.sum_cons] using hadd

lemma Helper_list_slope (B : List Term) (N : ℕ) (hN : 0 < N) (l r : ℚ) (ξ : ℝ)
    (hv : valid B = true) (hξ : ξ ∈ Set.Icc (l:ℝ) (r:ℝ)) :
    Inside ((B.map fun t => mul (mul (pt t.a) (kerN t N l r))
        ((t.μ - r)/t.v, (t.μ - l)/t.v)).foldr
      (fun u w => (u.1 + w.1, u.2 + w.2)) (0,0)) (deriv (F B) ξ) := by
  induction B with
  | nil =>
      have hpos0 : ∀ t ∈ ([] : List Term), 0 < (t.v:ℝ) := by intro t ht; simp at ht
      have hd := Helper_F_deriv [] ξ hpos0
      rw [hd]
      simp [Inside]
  | cons t ts ih =>
      have hvt : 0 < (t.v:ℝ) := Helper_valid_pos (t::ts) hv t (by simp)
      have hvts : valid ts = true := by
        unfold valid at hv ⊢
        rw [List.all_eq_true] at hv ⊢
        intro s hs
        exact hv s (by simp [hs])
      have hpos_ts : ∀ s ∈ ts, 0 < (s.v:ℝ) := Helper_valid_pos ts hvts
      have ih' := ih hvts
      have htbox := Helper_term_box t N hN l r ξ hvt hξ
      have hslope := Helper_slope_inside t l r ξ hvt hξ
      have hmul := Helper_mul_sound (mul (pt t.a) (kerN t N l r))
        ((t.μ - r)/t.v, (t.μ - l)/t.v)
        ((t.a:ℝ) * Real.exp (-((ξ - (t.μ:ℝ))^2)/(2*(t.v:ℝ))))
        (((t.μ:ℝ) - ξ)/(t.v:ℝ)) htbox hslope
      have hpos_all : ∀ s ∈ (t::ts), 0 < (s.v:ℝ) := Helper_valid_pos (t::ts) hv
      have hFd_t : deriv (F (t::ts)) ξ = termDeriv t ξ + deriv (F ts) ξ := by
        have h1 := Helper_F_deriv (t::ts) ξ hpos_all
        have h2 := Helper_F_deriv ts ξ hpos_ts
        rw [h1, h2]
        simp [List.map_cons, List.sum_cons]
      rw [hFd_t]
      have hadd := Helper_add_sound
        (mul (mul (pt t.a) (kerN t N l r)) ((t.μ - r)/t.v, (t.μ - l)/t.v))
        ((ts.map fun t => mul (mul (pt t.a) (kerN t N l r))
          ((t.μ - r)/t.v, (t.μ - l)/t.v)).foldr
          (fun u w => (u.1 + w.1, u.2 + w.2)) (0,0))
        (termDeriv t ξ) (deriv (F ts) ξ) hmul ih'
      simpa [List.map_cons, List.foldr_cons] using hadd

theorem encloseN (B : List Term) (N : ℕ) (hN : 0 < N) (l r : ℚ) (x : ℝ)
    (hv : valid B = true) (hx : x ∈ Set.Icc (l : ℝ) (r : ℝ)) :
    Inside (boxN B N l r false) (F B x) ∧ Inside (boxN B N l r true) (deriv (F B) x) := by
  constructor
  · have h := Helper_list_value B N hN l r x hv hx
    have hbox : boxN B N l r false =
        (B.map fun t => mul (pt t.a) (kerN t N l r)).foldr
          (fun u w => (u.1 + w.1, u.2 + w.2)) (0,0) := by
      simp [boxN]
    rw [hbox]
    exact h
  · have h := Helper_list_slope B N hN l r x hv hx
    have hbox : boxN B N l r true =
        (B.map fun t => mul (mul (pt t.a) (kerN t N l r))
          ((t.μ - r)/t.v, (t.μ - l)/t.v)).foldr
          (fun u w => (u.1 + w.1, u.2 + w.2)) (0,0) := by
      simp [boxN]
    rw [hbox]
    exact h

end SQ6
