module

public import Lemmas.Defs
public import Lemmas.Centered

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_cluster_ordered_triple {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ u v w : ℝ, u < v ∧ v < w ∧
      (u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z) ∧ (w = x ∨ w = y ∨ w = z) := by
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · rcases lt_or_gt_of_ne hxz with h2 | h2
    · rcases lt_or_gt_of_ne hyz with h3 | h3
      · exact ⟨x, y, z, h1, h3, by simp, by simp, by simp⟩
      · exact ⟨x, z, y, h2, h3, by simp, by simp, by simp⟩
    · exact ⟨z, x, y, h2, h1, by simp, by simp, by simp⟩
  · rcases lt_or_gt_of_ne hxz with h2 | h2
    · exact ⟨y, x, z, h1, h2, by simp, by simp, by simp⟩
    · rcases lt_or_gt_of_ne hyz with h3 | h3
      · exact ⟨y, z, x, h3, h2, by simp, by simp, by simp⟩
      · exact ⟨z, y, x, h3, h1, by simp, by simp, by simp⟩

lemma Helper_cluster_sign_const {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hne : ∀ x ∈ Set.Icc a b, g x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 < g x) ∨ (∀ x ∈ Set.Icc a b, g x < 0) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt hab⟩
  rcases lt_or_gt_of_ne (hne a ha) with hna | hpa
  · right
    intro x hx
    by_contra hnot
    push_neg at hnot
    have hxpos : 0 < g x := lt_of_le_of_ne hnot (hne x hx).symm
    have hsub := (isPreconnected_Icc (a := a) (b := b)).intermediate_value ha hx hg
    have h0 : (0 : ℝ) ∈ Set.Icc (g a) (g x) := ⟨le_of_lt hna, le_of_lt hxpos⟩
    obtain ⟨z, hzmem, hz0⟩ := hsub h0
    exact hne z hzmem hz0
  · left
    intro x hx
    by_contra hnot
    push_neg at hnot
    have hxneg : g x < 0 := lt_of_le_of_ne hnot (hne x hx)
    have hsub := (isPreconnected_Icc (a := a) (b := b)).intermediate_value hx ha hg
    have h0 : (0 : ℝ) ∈ Set.Icc (g x) (g a) := ⟨le_of_lt hxneg, le_of_lt hpa⟩
    obtain ⟨z, hzmem, hz0⟩ := hsub h0
    exact hne z hzmem hz0

lemma Helper_cluster_no_three_roots {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hmono : StrictMonoOn (deriv f) (Set.Icc a b) ∨ StrictAntiOn (deriv f) (Set.Icc a b))
    {u v w : ℝ} (huv : u < v) (hvw : v < w)
    (hu : u ∈ Set.Icc a b) (hw : w ∈ Set.Icc a b)
    (hu0 : f u = 0) (hv0 : f v = 0) (hw0 : f w = 0) : False := by
  have hv : v ∈ Set.Icc a b := ⟨le_trans hu.1 huv.le, le_trans hvw.le hw.2⟩
  have huw : Set.Icc u v ⊆ Set.Icc a b := by
    intro x hx
    exact ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩
  have hvw' : Set.Icc v w ⊆ Set.Icc a b := by
    intro x hx
    exact ⟨le_trans hv.1 hx.1, le_trans hx.2 hw.2⟩
  obtain ⟨ξ1, hξ1, hξ1zero⟩ :=
    exists_deriv_eq_zero huv (hfcont.mono huw) (by rw [hu0, hv0])
  obtain ⟨ξ2, hξ2, hξ2zero⟩ :=
    exists_deriv_eq_zero hvw (hfcont.mono hvw') (by rw [hv0, hw0])
  have hξ1mem : ξ1 ∈ Set.Icc a b := huw ⟨hξ1.1.le, hξ1.2.le⟩
  have hξ2mem : ξ2 ∈ Set.Icc a b := hvw' ⟨hξ2.1.le, hξ2.2.le⟩
  have hlt : ξ1 < ξ2 := by linarith [hξ1.2, hξ2.1]
  rcases hmono with hm | hm
  · have h := hm hξ1mem hξ2mem hlt
    rw [hξ1zero, hξ2zero] at h
    exact lt_irrefl 0 h
  · have h := hm hξ1mem hξ2mem hlt
    rw [hξ1zero, hξ2zero] at h
    exact lt_irrefl 0 h

lemma Helper_cluster_card_le_two {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hmono : StrictMonoOn (deriv f) (Set.Icc a b) ∨ StrictAntiOn (deriv f) (Set.Icc a b)) :
    ∀ S : Finset ℝ, (∀ z ∈ S, z ∈ Set.Icc a b ∧ f z = 0) → S.card ≤ 2 := by
  intro S hS
  by_contra h
  push_neg at h
  obtain ⟨x, hxS, y, hyS, z, hzS, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
  obtain ⟨u, v, w, huv, hvw, hu, hv, hw⟩ := Helper_cluster_ordered_triple hxy hxz hyz
  have huS : u ∈ S := by rcases hu with rfl | rfl | rfl <;> assumption
  have hvS : v ∈ S := by rcases hv with rfl | rfl | rfl <;> assumption
  have hwS : w ∈ S := by rcases hw with rfl | rfl | rfl <;> assumption
  exact Helper_cluster_no_three_roots hab hfcont hmono huv hvw
    (hS u huS).1 (hS w hwS).1 (hS u huS).2 (hS v hvS).2 (hS w hwS).2

lemma Helper_cluster_root_exists {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hprod : f a * f b < 0) :
    ∃ z ∈ Set.Ioo a b, f z = 0 := by
  rcases mul_neg_iff.mp hprod with ⟨hpa, hnb⟩ | ⟨hna, hpb⟩
  · obtain ⟨z, hz, hz0⟩ := (intermediate_value_Ioo' hab.le hfcont)
      (show (0:ℝ) ∈ Set.Ioo (f b) (f a) from ⟨hnb, hpa⟩)
    exact ⟨z, hz, hz0⟩
  · obtain ⟨z, hz, hz0⟩ := (intermediate_value_Ioo hab.le hfcont)
      (show (0:ℝ) ∈ Set.Ioo (f a) (f b) from ⟨hna, hpb⟩)
    exact ⟨z, hz, hz0⟩

lemma Helper_cluster_pair_no_zero_deriv {f : ℝ → ℝ} {a b x y : ℝ}
    (hab : a < b) (hax : a < x) (hyb : y < b) (hxy : x ≤ y)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hfdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hfa : f a ≠ 0) (hfb : f b ≠ 0)
    (hsign : (f a < 0 ∧ 0 < f b) ∨ (0 < f a ∧ f b < 0))
    (hfx : f x = 0) (hfy : f y = 0)
    (hmono : StrictMonoOn (deriv f) (Set.Icc a b) ∨ StrictAntiOn (deriv f) (Set.Icc a b)) :
    ∀ p ∈ Set.Icc x y, deriv f p ≠ 0 := by
  have hxb : x < b := lt_of_le_of_lt hxy hyb
  have hay : a < y := lt_of_lt_of_le hax hxy
  have hsub_ax : Set.Icc a x ⊆ Set.Icc a b := by
    intro t ht; exact ⟨ht.1, le_trans ht.2 hxb.le⟩
  have hsub_yb : Set.Icc y b ⊆ Set.Icc a b := by
    intro t ht; exact ⟨le_trans hay.le ht.1, ht.2⟩
  have hsub_ax_ioo : Set.Ioo a x ⊆ Set.Ioo a b := by
    intro t ht; exact ⟨ht.1, lt_trans ht.2 hxb⟩
  have hsub_yb_ioo : Set.Ioo y b ⊆ Set.Ioo a b := by
    intro t ht; exact ⟨lt_trans hay ht.1, ht.2⟩
  obtain ⟨α, hα, hαeq⟩ := exists_deriv_eq_slope f hax (hfcont.mono hsub_ax) (hfdiff.mono hsub_ax_ioo)
  obtain ⟨β, hβ, hβeq⟩ := exists_deriv_eq_slope f hyb (hfcont.mono hsub_yb) (hfdiff.mono hsub_yb_ioo)
  have hαeq' : deriv f α = - f a / (x - a) := by rw [hαeq, hfx]; ring
  have hβeq' : deriv f β = f b / (b - y) := by rw [hβeq, hfy]; ring
  have hα_mem : α ∈ Set.Icc a b := ⟨hα.1.le, le_trans hα.2.le hxb.le⟩
  have hβ_mem : β ∈ Set.Icc a b := ⟨le_trans hay.le hβ.1.le, hβ.2.le⟩
  have hαx : α < x := hα.2
  have hyβ : y < β := hβ.1
  intro p hp
  have hαp : α < p := lt_of_lt_of_le hαx hp.1
  have hpβ : p < β := lt_of_le_of_lt hp.2 hyβ
  have hp_mem : p ∈ Set.Icc a b := ⟨le_trans hax.le hp.1, le_trans hp.2 hyb.le⟩
  rcases hsign with ⟨hna, hpb⟩ | ⟨hpa, hnb⟩
  · have hαpos : 0 < deriv f α := by
      rw [hαeq']; exact div_pos (by linarith) (by linarith)
    have hβpos : 0 < deriv f β := by
      rw [hβeq']; exact div_pos hpb (by linarith)
    rcases hmono with hm | hm
    · have h1 := hm hα_mem hp_mem hαp
      have h2 := hm hp_mem hβ_mem hpβ
      linarith
    · have h1 := hm hα_mem hp_mem hαp
      have h2 := hm hp_mem hβ_mem hpβ
      linarith
  · have hαneg : deriv f α < 0 := by
      rw [hαeq']; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hβneg : deriv f β < 0 := by
      rw [hβeq']; exact div_neg_of_neg_of_pos hnb (by linarith)
    rcases hmono with hm | hm
    · have h1 := hm hα_mem hp_mem hαp
      have h2 := hm hp_mem hβ_mem hpβ
      linarith
    · have h1 := hm hα_mem hp_mem hαp
      have h2 := hm hp_mem hβ_mem hpβ
      linarith

lemma Helper_cluster_no_two_roots {f : ℝ → ℝ} {a b x y : ℝ}
    (hxa : a ≤ x) (hyb : y ≤ b) (hxy : x < y)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hfx : f x = 0) (hfy : f y = 0)
    (hnozero : ∀ p ∈ Set.Icc x y, deriv f p ≠ 0) : False := by
  have hsub : Set.Icc x y ⊆ Set.Icc a b := by
    intro t ht; exact ⟨le_trans hxa ht.1, le_trans ht.2 hyb⟩
  obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hxy (hfcont.mono hsub) (by rw [hfx, hfy])
  exact hnozero ξ ⟨hξ.1.le, hξ.2.le⟩ hξ0

theorem cluster (B : List Term) (c : Cell) (κ : ℚ) (hlr : c.l < c.r) (hκ : 0 < κ)
    (hdd : ∀ x ∈ Closed c, (κ:ℝ) ≤ |iteratedDeriv 2 (F B) x|) :
    (∀ S : Finset ℝ, (∀ z ∈ S, z ∈ Closed c ∧ F B z = 0) → S.card ≤ 2) ∧
    (F B (c.l : ℝ) * F B (c.r : ℝ) < 0 →
      ∃ z ∈ Set.Ioo (c.l : ℝ) (c.r : ℝ), F B z = 0 ∧ deriv (F B) z ≠ 0 ∧
        ∀ y ∈ Closed c, F B y = 0 → y = z) := by
  set f : ℝ → ℝ := F B with hf_def
  have hf : ContDiff ℝ ⊤ f := Helper_centered_contDiff B
  have hab : (c.l : ℝ) < (c.r : ℝ) := by exact_mod_cast hlr
  have hκR : (0:ℝ) < (κ:ℝ) := by exact_mod_cast hκ
  have hfcont : ContinuousOn f (Set.Icc (c.l:ℝ) (c.r:ℝ)) := hf.continuous.continuousOn
  have hfdiff : DifferentiableOn ℝ f (Set.Ioo (c.l:ℝ) (c.r:ℝ)) :=
    (hf.differentiable (by simp)).differentiableOn
  have hgne : ∀ x ∈ Set.Icc (c.l:ℝ) (c.r:ℝ), iteratedDeriv 2 f x ≠ 0 := by
    intro x hx
    have h := hdd x hx
    intro hz
    rw [hz, abs_zero] at h
    linarith
  have hgcont : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_top
  have hsign_const := Helper_cluster_sign_const hab hgcont.continuousOn hgne
  have hdd2 : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [← iteratedDeriv_one (f := f)]
    rw [← iteratedDeriv_succ (n := 1) (f := f)]
  have hderiv_cont : Continuous (deriv f) := by
    have h1 : Continuous (iteratedDeriv 1 f) := hf.continuous_iteratedDeriv 1 le_top
    rwa [iteratedDeriv_one] at h1
  have hmono : StrictMonoOn (deriv f) (Set.Icc (c.l:ℝ) (c.r:ℝ)) ∨
      StrictAntiOn (deriv f) (Set.Icc (c.l:ℝ) (c.r:ℝ)) := by
    rcases hsign_const with hpos | hneg
    · left
      refine strictMonoOn_of_deriv_pos (convex_Icc (c.l:ℝ) (c.r:ℝ)) hderiv_cont.continuousOn ?_
      intro x hx
      have hxmem : x ∈ Set.Icc (c.l:ℝ) (c.r:ℝ) := interior_subset hx
      rw [hdd2]
      exact hpos x hxmem
    · right
      refine strictAntiOn_of_deriv_neg (convex_Icc (c.l:ℝ) (c.r:ℝ)) hderiv_cont.continuousOn ?_
      intro x hx
      have hxmem : x ∈ Set.Icc (c.l:ℝ) (c.r:ℝ) := interior_subset hx
      rw [hdd2]
      exact hneg x hxmem
  constructor
  · intro S hS
    exact Helper_cluster_card_le_two hab hfcont hmono S hS
  · intro hprod
    have hfa_ne : f (c.l:ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have hfb_ne : f (c.r:ℝ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod
    have hsign : (f (c.l:ℝ) < 0 ∧ 0 < f (c.r:ℝ)) ∨ (0 < f (c.l:ℝ) ∧ f (c.r:ℝ) < 0) := by
      rcases mul_neg_iff.mp hprod with h | h
      · exact Or.inr ⟨h.1, h.2⟩
      · exact Or.inl ⟨h.1, h.2⟩
    obtain ⟨z0, hz0, hz0zero⟩ := Helper_cluster_root_exists hab hfcont hprod
    have huniq : ∀ y ∈ Closed c, f y = 0 → y = z0 := by
      intro y hy hy0
      have hy_ioo : y ∈ Set.Ioo (c.l:ℝ) (c.r:ℝ) := by
        constructor
        · refine lt_of_le_of_ne hy.1 ?_
          intro h; rw [← h] at hy0; exact hfa_ne hy0
        · refine lt_of_le_of_ne hy.2 ?_
          intro h; rw [h] at hy0; exact hfb_ne hy0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpair := Helper_cluster_pair_no_zero_deriv hab hy_ioo.1 hz0.2 (le_of_lt hlt)
          hfcont hfdiff hfa_ne hfb_ne hsign hy0 hz0zero hmono
        exact Helper_cluster_no_two_roots hy_ioo.1.le hz0.2.le hlt hfcont hy0 hz0zero hpair
      · have hpair := Helper_cluster_pair_no_zero_deriv hab hz0.1 hy_ioo.2 (le_of_lt hgt)
          hfcont hfdiff hfa_ne hfb_ne hsign hz0zero hy0 hmono
        exact Helper_cluster_no_two_roots hz0.1.le hy_ioo.2.le hgt hfcont hz0zero hy0 hpair
    have hsimple : deriv f z0 ≠ 0 := by
      have hpair := Helper_cluster_pair_no_zero_deriv hab hz0.1 hz0.2 le_rfl
        hfcont hfdiff hfa_ne hfb_ne hsign hz0zero hz0zero hmono
      exact hpair z0 ⟨le_rfl, le_rfl⟩
    refine ⟨z0, hz0, hz0zero, hsimple, huniq⟩

end SQ6
