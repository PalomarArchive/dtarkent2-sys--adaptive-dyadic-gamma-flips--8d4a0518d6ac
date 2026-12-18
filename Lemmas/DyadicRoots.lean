module

public import Lemmas.DyadicErr
public import Lemmas.Centered
public import Lemmas.Cluster
public import Lemmas.VrunSound

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open SQ4
namespace SQ6

def rootSet (B : List Term) (L R : ℚ) : Set ℝ :=
  {z : ℝ | z ∈ Set.Icc (L:ℝ) (R:ℝ) ∧ F B z = 0}

lemma Helper_root_isolate (B : List Term) (z : ℝ) (hdz : deriv (F B) z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - z| < δ → deriv (F B) y ≠ 0 := by
  have hcontD : Continuous (deriv (F B)) :=
    (Helper_centered_contDiff B).continuous_deriv (by simp)
  have hca : ContinuousAt (deriv (F B)) z := hcontD.continuousAt
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨δ, hδpos, hδ⟩ := hca |deriv (F B) z| (abs_pos.mpr hdz)
  refine ⟨δ, hδpos, fun y hy => ?_⟩
  have hlt := hδ (by rw [Real.dist_eq]; exact hy)
  rw [Real.dist_eq] at hlt
  intro h0
  rw [h0] at hlt
  have hzeq : |(0:ℝ) - deriv (F B) z| = |deriv (F B) z| := by simp
  rw [hzeq] at hlt
  exact lt_irrefl _ hlt

lemma Helper_rolle_unique (B : List Term) (z : ℝ) (δ : ℝ) (hδpos : 0 < δ)
    (hδ : ∀ y : ℝ, |y - z| < δ → deriv (F B) y ≠ 0)
    (y : ℝ) (hy : |y - z| < δ) (hyz : y ≠ z) (hFz : F B z = 0) (hFy : F B y = 0) : False := by
  have hcontF : Continuous (F B) := (Helper_centered_contDiff B).continuous
  rcases lt_or_gt_of_ne hyz with hlt | hgt
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_zero hlt hcontF.continuousOn (by rw [hFy, hFz])
    have hc1 : |c - z| < δ := by
      have hcz : c < z := hc.2
      have hcy : y < c := hc.1
      have hy2 : |y - z| = z - y := by
        rw [abs_of_neg (by linarith : y - z < 0)]
        ring
      rw [abs_of_neg (by linarith : c - z < 0)]
      linarith
    exact hδ c hc1 hcd
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_zero hgt hcontF.continuousOn (by rw [hFz, hFy])
    have hc1 : |c - z| < δ := by
      have hcz : z < c := hc.1
      have hcy : c < y := hc.2
      have hy2 : |y - z| = y - z := abs_of_pos (by linarith : 0 < y - z)
      rw [abs_of_pos (by linarith : 0 < c - z)]
      linarith
    exact hδ c hc1 hcd

lemma Helper_root_finite (B : List Term) (L R : ℚ) (hv : valid B = true)
    (hL : F B (L:ℝ) ≠ 0) (hR : F B (R:ℝ) ≠ 0)
    (hsimple : ∀ z ∈ Set.Icc (L:ℝ) (R:ℝ), F B z = 0 → deriv (F B) z ≠ 0) :
    (rootSet B L R).Finite := by
  have hcontF : Continuous (F B) := (Helper_centered_contDiff B).continuous
  have hSclosed : IsClosed {y : ℝ | F B y = 0} :=
    isClosed_eq hcontF (continuous_const : Continuous fun _ : ℝ => (0:ℝ))
  have hScomp : IsCompact (rootSet B L R) :=
    isCompact_Icc.inter_right hSclosed
  have hiso : ∀ z : (rootSet B L R), ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - (z:ℝ)| < δ → deriv (F B) y ≠ 0 := by
    intro z
    exact Helper_root_isolate B (z:ℝ) (hsimple z z.2.1 z.2.2)
  choose δ hδpos hδ using hiso
  let U : (rootSet B L R) → Set ℝ := fun z => {y : ℝ | |y - (z:ℝ)| < δ z}
  have hUopen : ∀ z, IsOpen (U z) := by
    intro z
    have hb : U z = Metric.ball (z:ℝ) (δ z) := by
      ext y
      simp [U, Metric.mem_ball, Real.dist_eq]
    rw [hb]
    exact Metric.isOpen_ball
  have hcover : rootSet B L R ⊆ ⋃ z : (rootSet B L R), U z := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    simp only [U, Set.mem_ofPred_eq]
    simpa using hδpos ⟨y, hy⟩
  obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover U hUopen hcover
  have hsub : rootSet B L R ⊆ ((t.image fun z : (rootSet B L R) => (z:ℝ)) : Set ℝ) := by
    intro y hy
    have hy' := ht hy
    simp only [Set.mem_iUnion, exists_prop] at hy'
    obtain ⟨z, hzt, hyU⟩ := hy'
    have hzeq : y = (z:ℝ) := by
      by_contra hne
      exact Helper_rolle_unique B (z:ℝ) (δ z) (hδpos z) (hδ z) y hyU hne z.2.2 hy.2
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨z, hzt, hzeq.symm⟩
  exact (Finset.finite_toSet (t.image fun z : (rootSet B L R) => (z:ℝ))).subset hsub

lemma Helper_root_finset (B : List Term) (L R : ℚ) (hv : valid B = true)
    (hL : F B (L:ℝ) ≠ 0) (hR : F B (R:ℝ) ≠ 0)
    (hsimple : ∀ z ∈ Set.Icc (L:ℝ) (R:ℝ), F B z = 0 → deriv (F B) z ≠ 0) :
    ∃ Zf : Finset ℝ,
      (∀ z ∈ Zf, z ∈ Set.Icc (L:ℝ) (R:ℝ) ∧ F B z = 0) ∧
      (∀ z ∈ Set.Icc (L:ℝ) (R:ℝ), F B z = 0 → z ∈ Zf) := by
  have hf := Helper_root_finite B L R hv hL hR hsimple
  refine ⟨Set.Finite.toFinset hf, ?_, ?_⟩
  · intro z hz
    exact (Set.Finite.mem_toFinset hf).mp hz
  · intro z hz hF
    exact (Set.Finite.mem_toFinset hf).mpr ⟨hz, hF⟩

lemma Helper_deriv_local (B : List Term) (z : ℝ) (hdz : deriv (F B) z ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : ℝ, |y - z| < ρ →
      |deriv (F B) y - deriv (F B) z| < |deriv (F B) z| / 2 ∧
      |deriv (F B) z| / 2 ≤ |deriv (F B) y| ∧
      deriv (F B) y * deriv (F B) z > 0 := by
  have hcontD : Continuous (deriv (F B)) :=
    (Helper_centered_contDiff B).continuous_deriv (by simp)
  have hca : ContinuousAt (deriv (F B)) z := hcontD.continuousAt
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨ρ, hρpos, hρ⟩ := hca (|deriv (F B) z| / 2)
    (by have h := abs_pos.mpr hdz; linarith)
  refine ⟨ρ, hρpos, fun y hy => ?_⟩
  have hlt := hρ (by rw [Real.dist_eq]; exact hy)
  rw [Real.dist_eq] at hlt
  refine ⟨hlt, ?_, ?_⟩
  · have htri : |deriv (F B) z| ≤
        |deriv (F B) y| + |deriv (F B) y - deriv (F B) z| := by
      calc |deriv (F B) z| = |(deriv (F B) z - deriv (F B) y) + deriv (F B) y| := by ring_nf
        _ ≤ |deriv (F B) z - deriv (F B) y| + |deriv (F B) y| := abs_add_le _ _
        _ = |deriv (F B) y - deriv (F B) z| + |deriv (F B) y| := by rw [abs_sub_comm]
        _ = |deriv (F B) y| + |deriv (F B) y - deriv (F B) z| := by ring
    linarith
  · rcases lt_or_gt_of_ne hdz with hneg | hpos
    · have hb : deriv (F B) z < 0 := hneg
      have h1 : |deriv (F B) z| = -deriv (F B) z := abs_of_neg hb
      rw [h1] at hlt
      have hle := le_abs_self (deriv (F B) y - deriv (F B) z)
      have hyneg : deriv (F B) y < 0 := by linarith
      exact mul_pos_of_neg_of_neg hyneg hb
    · have hb : 0 < deriv (F B) z := hpos
      have h1 : |deriv (F B) z| = deriv (F B) z := abs_of_pos hb
      rw [h1] at hlt
      have hle : -(deriv (F B) y - deriv (F B) z) ≤ |deriv (F B) y - deriv (F B) z| :=
        neg_le_abs _
      have hypos : 0 < deriv (F B) y := by linarith
      exact mul_pos hypos hb

lemma Helper_mvt_value (B : List Term) (z x m ε : ℝ)
    (hFz : F B z = 0)
    (hx : |x - z| < ε)
    (hder_lo : ∀ y : ℝ, |y - z| < ε → m ≤ |deriv (F B) y|)
    (hder_sign : ∀ y : ℝ, |y - z| < ε → deriv (F B) y * deriv (F B) z > 0) :
    (m * |x - z| ≤ |F B x|) ∧
    (x < z → F B x * deriv (F B) z < 0) ∧
    (z < x → F B x * deriv (F B) z > 0) := by
  have hcontF : Continuous (F B) := (Helper_centered_contDiff B).continuous
  have hdiff : Differentiable ℝ (F B) := (Helper_centered_contDiff B).differentiable (by simp)
  rcases lt_trichotomy x z with hlt | heq | hgt
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (F B) hlt
      hcontF.continuousOn hdiff.differentiableOn
    have hcz : |c - z| < ε := by
      have hc1 : x < c := hc.1
      have hc2 : c < z := hc.2
      have hxz : |x - z| = z - x := by
        rw [abs_of_neg (by linarith : x - z < 0)]
        ring
      rw [abs_of_neg (by linarith : c - z < 0)]
      linarith
    have hlo := hder_lo c hcz
    have hsgn := hder_sign c hcz
    have hFx : F B x = deriv (F B) c * (x - z) := by
      rw [hcd, hFz]
      have hne : z - x ≠ 0 := by linarith
      field_simp
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hFx, abs_mul]
      exact mul_le_mul_of_nonneg_right hlo (abs_nonneg _)
    · intro _
      rw [hFx]
      have hxz : x - z < 0 := by linarith
      have hring : deriv (F B) c * (x - z) * deriv (F B) z
          = (deriv (F B) c * deriv (F B) z) * (x - z) := by ring
      rw [hring]
      exact mul_neg_of_pos_of_neg hsgn hxz
    · intro h; linarith
  · subst x
    simp [hFz]
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (F B) hgt
      hcontF.continuousOn hdiff.differentiableOn
    have hcz : |c - z| < ε := by
      have hc1 : z < c := hc.1
      have hc2 : c < x := hc.2
      have hxz : |x - z| = x - z := abs_of_pos (by linarith : 0 < x - z)
      rw [abs_of_pos (by linarith : 0 < c - z)]
      linarith
    have hlo := hder_lo c hcz
    have hsgn := hder_sign c hcz
    have hFx : F B x = deriv (F B) c * (x - z) := by
      rw [hcd, hFz]
      have hne : x - z ≠ 0 := by linarith
      field_simp
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hFx, abs_mul]
      exact mul_le_mul_of_nonneg_right hlo (abs_nonneg _)
    · intro h; linarith
    · intro _
      rw [hFx]
      have hxz : 0 < x - z := by linarith
      have hring : deriv (F B) c * (x - z) * deriv (F B) z
          = (deriv (F B) c * deriv (F B) z) * (x - z) := by ring
      rw [hring]
      exact mul_pos hsgn hxz

end SQ6
