module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_C_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity

lemma Helper_sqrt9 : Real.sqrt 9 = (3 : ℝ) := by norm_num
lemma Helper_sqrt4 : Real.sqrt 4 = (2 : ℝ) := by norm_num

lemma Helper_p_eq (v y : ℝ) (hv : 0 < v) :
    GL3.p v y = Real.exp (-(y^2)/(2*v)) / (Real.sqrt (2*Real.pi) * Real.sqrt v) := by
  unfold GL3.p
  rw [show 2 * Real.pi * v = (2 * Real.pi) * v by ring]
  rw [Real.sqrt_mul (by positivity)]

lemma Helper_p9 (y : ℝ) :
    GL3.p 9 y = Real.exp (-(y^2)/18) / (Real.sqrt (2*Real.pi) * 3) := by
  rw [Helper_p_eq 9 y (by norm_num), Helper_sqrt9]
  norm_num

lemma Helper_p4 (y : ℝ) :
    GL3.p 4 y = Real.exp (-(y^2)/8) / (Real.sqrt (2*Real.pi) * 2) := by
  rw [Helper_p_eq 4 y (by norm_num), Helper_sqrt4]
  norm_num

lemma Helper_p3 (y : ℝ) :
    GL3.p 3 y = Real.exp (-(y^2)/6) / (Real.sqrt (2*Real.pi) * Real.sqrt 3) := by
  rw [Helper_p_eq 3 y (by norm_num)]
  norm_num

lemma Helper_p_zero (v : ℝ) (hv : 0 < v) :
    GL3.p v 0 = 1 / (Real.sqrt (2*Real.pi) * Real.sqrt v) := by
  rw [Helper_p_eq v 0 hv]
  simp

lemma Helper_p_pos (v y : ℝ) (hv : 0 < v) : 0 < GL3.p v y := by
  rw [Helper_p_eq v y hv]
  exact div_pos (Real.exp_pos _) (mul_pos Helper_C_pos (Real.sqrt_pos.mpr hv))

lemma Helper_reduced_AB : GL3.Reduced rem42AB := by
  unfold GL3.Reduced
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [rem42AB]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [rem42AB] at h ⊢

lemma Helper_reduced_ABC : GL3.Reduced rem42ABC := by
  unfold GL3.Reduced
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [rem42ABC]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [rem42ABC] at h ⊢

lemma Helper_G_AB_base (x : ℝ) :
    GL3.G rem42AB x = -2 * GL3.p 9 x + GL3.p 4 x := by
  unfold GL3.G
  rw [Fin.sum_univ_two]
  simp [rem42AB]

lemma Helper_G_ABC_base (x : ℝ) :
    GL3.G rem42ABC x = -2 * GL3.p 9 x + GL3.p 4 x + GL3.p 3 x := by
  unfold GL3.G
  rw [Fin.sum_univ_three]
  simp [rem42ABC]

lemma Helper_G_AB (x : ℝ) :
    GL3.G rem42AB x =
      Real.exp (-(x^2)/18) / Real.sqrt (2*Real.pi) *
        (-(2/3) + (1/2) * Real.exp (-(5*x^2)/72)) := by
  rw [Helper_G_AB_base x, Helper_p9, Helper_p4]
  have hE : Real.exp (-(x^2)/8) = Real.exp (-(x^2)/18) * Real.exp (-(5*x^2)/72) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE]
  have hC := Helper_C_pos
  field_simp

lemma Helper_G_ABC (x : ℝ) :
    GL3.G rem42ABC x =
      Real.exp (-(x^2)/18) / Real.sqrt (2*Real.pi) *
        (-(2/3) + (1/2) * Real.exp (-(5*x^2)/72) +
          (1 / Real.sqrt 3) * Real.exp (-(x^2)/9)) := by
  rw [Helper_G_ABC_base x, Helper_p9, Helper_p4, Helper_p3]
  have hE4 : Real.exp (-(x^2)/8) = Real.exp (-(x^2)/18) * Real.exp (-(5*x^2)/72) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE3 : Real.exp (-(x^2)/6) = Real.exp (-(x^2)/18) * Real.exp (-(x^2)/9) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE4, hE3]
  have hC := Helper_C_pos
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

lemma Helper_exp_neg_sq_le_one (x : ℝ) :
    Real.exp (-(5*x^2)/72) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg x]

lemma Helper_G_AB_neg (x : ℝ) : GL3.G rem42AB x < 0 := by
  rw [Helper_G_AB x]
  have hpos : 0 < Real.exp (-(x^2)/18) / Real.sqrt (2*Real.pi) := by positivity
  have hle := Helper_exp_neg_sq_le_one x
  have hbr : -(2/3:ℝ) + (1/2) * Real.exp (-(5*x^2)/72) < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg hpos hbr

lemma Helper_G_ABC_even (x : ℝ) :
    GL3.G rem42ABC (-x) = GL3.G rem42ABC x := by
  rw [Helper_G_ABC (-x), Helper_G_ABC x]
  have hx2 : (-x)^2 = x^2 := by ring
  rw [hx2]

lemma Helper_H_ABC_3_0 :
    GL3.H rem42ABC 3 0 =
      (1 / Real.sqrt (2*Real.pi)) * (1 - 2 / Real.sqrt 6) := by
  unfold GL3.H
  have hf : (Finset.univ.filter (fun i : Fin 3 => (3:ℝ) < rem42ABC.v i)) = {0, 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> simp [rem42ABC] <;> norm_num
  rw [hf]
  simp [rem42ABC]
  norm_num
  rw [Helper_p_zero 6 (by norm_num), Helper_p_zero 1 (by norm_num), Real.sqrt_one]
  have hC := Helper_C_pos
  have hs6 : Real.sqrt 6 ≠ 0 := by positivity
  field_simp
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ (2:ℝ))]
  ring

lemma Helper_H_ABC_3_0_pos : 0 < GL3.H rem42ABC 3 0 := by
  rw [Helper_H_ABC_3_0]
  have hs6 : (2:ℝ) < Real.sqrt 6 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (4:ℝ) < 6)
    rw [Helper_sqrt4] at h
    exact h
  have hs6pos : 0 < Real.sqrt 6 := by positivity
  have hlt : 2 / Real.sqrt 6 < 1 := by
    rw [div_lt_one hs6pos]
    exact hs6
  have hpos : 0 < 1 - 2 / Real.sqrt 6 := by linarith
  exact mul_pos (one_div_pos.mpr Helper_C_pos) hpos

lemma Helper_H_AB_4_0 : GL3.H rem42AB 4 0 = -2 * GL3.p 5 0 := by
  unfold GL3.H
  have hf : (Finset.univ.filter (fun i : Fin 2 => (4:ℝ) < rem42AB.v i)) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i <;> simp [rem42AB] <;> norm_num
  rw [hf]
  simp [rem42AB]
  norm_num

lemma Helper_H_ABC_4_0 : GL3.H rem42ABC 4 0 = -2 * GL3.p 5 0 := by
  unfold GL3.H
  have hf : (Finset.univ.filter (fun i : Fin 3 => (4:ℝ) < rem42ABC.v i)) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i <;> simp [rem42ABC] <;> norm_num
  rw [hf]
  simp [rem42ABC]
  norm_num

lemma Helper_H_AB_4_0_neg : GL3.H rem42AB 4 0 < 0 := by
  rw [Helper_H_AB_4_0]
  have h := Helper_p_pos 5 0 (by norm_num)
  linarith

lemma Helper_H_ABC_4_0_neg : GL3.H rem42ABC 4 0 < 0 := by
  rw [Helper_H_ABC_4_0]
  have h := Helper_p_pos 5 0 (by norm_num)
  linarith

lemma Helper_wide_AB : GL3.wide rem42AB = {0} := by
  ext i
  fin_cases i
  · simp only [GL3.wide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    simp [rem42AB]
    norm_num
  · simp only [GL3.wide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    simp [rem42AB]
    norm_num

lemma Helper_wide_ABC : GL3.wide rem42ABC = {0} := by
  ext i
  fin_cases i
  · simp only [GL3.wide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    simp [rem42ABC]
    intro j
    fin_cases j <;> norm_num [rem42ABC]
  · simp only [GL3.wide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    simp [rem42ABC]
    exact ⟨0, by norm_num [rem42ABC]⟩
  · simp only [GL3.wide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    simp [rem42ABC]
    exact ⟨0, by norm_num [rem42ABC]⟩

lemma Helper_V_AB : GL3.V rem42AB = 0 := by
  rw [GL3.V, Helper_wide_AB]
  simp [rem42AB]

lemma Helper_V_ABC : GL3.V rem42ABC = 0 := by
  rw [GL3.V, Helper_wide_ABC]
  simp [rem42ABC]

lemma Helper_lower_AB : GL3.lower rem42AB = {4} := by
  ext t
  simp [GL3.lower, rem42AB]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with h | h
    · rcases h2 with h2 | h2 <;> linarith
    · exact h.symm
  · intro ht
    subst t
    norm_num

lemma Helper_lower_ABC : GL3.lower rem42ABC = {4, 3} := by
  have himage : Finset.univ.image (fun i : Fin 3 => rem42ABC.v i) = {9, 4, 3} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [rem42ABC]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [rem42ABC]⟩
      · exact ⟨1, by simp [rem42ABC]⟩
      · exact ⟨2, by simp [rem42ABC]⟩
  rw [GL3.lower, himage]
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl
    · exfalso
      rcases h2 with ⟨i, hi⟩
      fin_cases i <;> simp [rem42ABC] at hi <;> linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), ⟨0, by norm_num [rem42ABC]⟩⟩
    · exact ⟨Or.inr (Or.inr rfl), ⟨0, by norm_num [rem42ABC]⟩⟩

lemma Helper_D_AB_4 : GL3.D rem42AB 4 = 1 := by
  unfold GL3.D
  have hf : (Finset.univ.filter (fun i : Fin 2 =>
      rem42AB.v i = 4 ∧ rem42AB.b i * GL3.H rem42AB 4 (rem42AB.μ i) < 0)) = {1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i
    · simp [rem42AB]
    · simp [rem42AB]
      simpa only [rem42AB] using Helper_H_AB_4_0_neg
  rw [hf]
  simp

lemma Helper_D_ABC_4 : GL3.D rem42ABC 4 = 1 := by
  unfold GL3.D
  have hf : (Finset.univ.filter (fun i : Fin 3 =>
      rem42ABC.v i = 4 ∧ rem42ABC.b i * GL3.H rem42ABC 4 (rem42ABC.μ i) < 0)) = {1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i
    · simp [rem42ABC]
    · simp [rem42ABC]
      simpa only [rem42ABC] using Helper_H_ABC_4_0_neg
    · simp [rem42ABC]
  rw [hf]
  simp

lemma Helper_D_ABC_3 : GL3.D rem42ABC 3 = 0 := by
  unfold GL3.D
  have hf : (Finset.univ.filter (fun i : Fin 3 =>
      rem42ABC.v i = 3 ∧ rem42ABC.b i * GL3.H rem42ABC 3 (rem42ABC.μ i) < 0)) = ∅ := by
    ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    fin_cases i
    · simp [rem42ABC]
    · simp [rem42ABC]
    · simp [rem42ABC]
      simpa only [rem42ABC] using le_of_lt Helper_H_ABC_3_0_pos
  rw [hf]
  simp

lemma Helper_refined_AB : GL3.refined rem42AB = 2 := by
  unfold GL3.refined
  rw [Helper_V_AB, Helper_lower_AB]
  simp [Helper_D_AB_4]

lemma Helper_refined_ABC : GL3.refined rem42ABC = 2 := by
  unfold GL3.refined
  rw [Helper_V_ABC, Helper_lower_ABC]
  simp [Finset.sum_insert, Helper_D_ABC_4, Helper_D_ABC_3]

lemma Helper_G_ABC_continuous : Continuous (fun x : ℝ => GL3.G rem42ABC x) := by
  unfold GL3.G GL3.p
  fun_prop

lemma Helper_G_ABC_zero_pos : 0 < GL3.G rem42ABC 0 := by
  rw [Helper_G_ABC 0]
  have hC := Helper_C_pos
  have hpos : 0 < Real.exp (-(0^2)/18) / Real.sqrt (2*Real.pi) := by positivity
  have hbr : 0 < -(2/3:ℝ) + (1/2) * Real.exp (-(5*0^2)/72) +
        (1 / Real.sqrt 3) * Real.exp (-(0^2)/9) := by
    rw [show -(5*0^2)/72 = (0:ℝ) by norm_num, show -(0^2)/9 = (0:ℝ) by norm_num,
      Real.exp_zero]
    have hs3pos : 0 < Real.sqrt 3 := by positivity
    have hs3lt6 : Real.sqrt 3 < 6 := by
      have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) < 36)
      have h36 : Real.sqrt 36 = (6:ℝ) := by norm_num
      rw [h36] at h
      exact h
    have h6 : (1:ℝ)/6 < 1 / Real.sqrt 3 := by
      rw [one_div_lt_one_div (by norm_num : (0:ℝ) < 6) hs3pos]
      exact hs3lt6
    linarith
  exact mul_pos hpos hbr

lemma Helper_exp_neg_le_inv_add (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 / (1 + t) := by
  rw [Real.exp_neg]
  have h := Real.add_one_le_exp t
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < Real.exp t := Real.exp_pos t
  have hinv : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := by
    rw [inv_le_inv₀ h2 h1]
    linarith
  simpa [one_div] using hinv

lemma Helper_G_ABC_4_neg : GL3.G rem42ABC 4 < 0 := by
  rw [Helper_G_ABC 4]
  have hE : 0 < Real.exp (-(4^2)/18) / Real.sqrt (2*Real.pi) := by positivity
  have h1 := Helper_exp_neg_le_inv_add ((5*4^2)/72) (by norm_num)
  have h1' : Real.exp (-(5*4^2)/72) ≤ (9/19 : ℝ) := by
    have hden : (1:ℝ) + (5*4^2)/72 = 19/9 := by norm_num
    rw [hden] at h1
    have hfrac : (1:ℝ)/(19/9) = 9/19 := by norm_num
    rw [hfrac] at h1
    simpa only [neg_div] using h1
  have h2 := Helper_exp_neg_le_inv_add ((4^2)/9) (by norm_num)
  have h2' : Real.exp (-(4^2)/9) ≤ (9/25 : ℝ) := by
    have hden : (1:ℝ) + (4^2)/9 = 25/9 := by norm_num
    rw [hden] at h2
    have hfrac : (1:ℝ)/(25/9) = 9/25 := by norm_num
    rw [hfrac] at h2
    simpa only [neg_div] using h2
  have hs3pos : 0 < Real.sqrt 3 := by positivity
  have hs3gt : (3/2:ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num
  have hinvlt : (1:ℝ)/Real.sqrt 3 < 2/3 := by
    rw [div_lt_iff₀ hs3pos]
    nlinarith
  have hhalf : (1/2) * Real.exp (-(5*4^2)/72) ≤ (1/2) * (9/19) := by
    apply mul_le_mul_of_nonneg_left h1' (by norm_num)
  have hprod : (1 / Real.sqrt 3) * Real.exp (-(4^2)/9) ≤ 6/25 := by
    calc
      (1 / Real.sqrt 3) * Real.exp (-(4^2)/9) ≤ (2/3) * (9/25) :=
        mul_le_mul (le_of_lt hinvlt) h2' (by positivity) (by norm_num)
      _ = 6/25 := by norm_num
  have hfinal : -(2/3:ℝ) + (1/2) * Real.exp (-(5*4^2)/72) +
        (1 / Real.sqrt 3) * Real.exp (-(4^2)/9) < 0 := by
    nlinarith [hhalf, hprod]
  exact mul_neg_of_pos_of_neg hE hfinal

lemma Helper_G_ABC_root_pos :
    ∃ x2 : ℝ, 0 < x2 ∧ GL3.G rem42ABC x2 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => GL3.G rem42ABC x) (Set.Icc (0:ℝ) 4) :=
    Helper_G_ABC_continuous.continuousOn
  have hmem : (0:ℝ) ∈ Set.Icc (GL3.G rem42ABC 4) (GL3.G rem42ABC 0) :=
    ⟨le_of_lt Helper_G_ABC_4_neg, le_of_lt Helper_G_ABC_zero_pos⟩
  have himg := intermediate_value_Icc' (show (0:ℝ) ≤ 4 by norm_num) hcont
  have hmemimg := himg hmem
  rcases hmemimg with ⟨x, hxIcc, hx0⟩
  change GL3.G rem42ABC x = 0 at hx0
  have hxne : x ≠ 0 := by
    intro hxeq
    rw [hxeq] at hx0
    linarith [Helper_G_ABC_zero_pos]
  exact ⟨x, lt_of_le_of_ne hxIcc.1 (Ne.symm hxne), hx0⟩

lemma Helper_roots :
    ∃ x1 x2 : ℝ, x1 < 0 ∧ 0 < x2 ∧
      GL3.G rem42ABC x1 = 0 ∧ GL3.G rem42ABC x2 = 0 := by
  rcases Helper_G_ABC_root_pos with ⟨x2, hx2pos, hx2zero⟩
  refine ⟨-x2, x2, by linarith, hx2pos, ?_, hx2zero⟩
  rw [Helper_G_ABC_even x2, hx2zero]

theorem remark42_unused_allowance :
    GL3.Reduced rem42AB ∧ GL3.Reduced rem42ABC ∧
    (∀ x : ℝ, GL3.G rem42AB x < 0) ∧
    (0 < GL3.H rem42ABC 3 0) ∧
    GL3.D rem42ABC 3 = 0 ∧
    GL3.refined rem42AB = 2 ∧
    GL3.refined rem42ABC = 2 ∧
    ∃ x1 x2 : ℝ, x1 < 0 ∧ 0 < x2 ∧ GL3.G rem42ABC x1 = 0 ∧ GL3.G rem42ABC x2 = 0 := by
  exact ⟨Helper_reduced_AB, Helper_reduced_ABC, Helper_G_AB_neg, Helper_H_ABC_3_0_pos,
    Helper_D_ABC_3, Helper_refined_AB, Helper_refined_ABC, Helper_roots⟩

end SQ6
