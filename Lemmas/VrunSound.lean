module

public import Lemmas.Defs
public import Lemmas.EncloseN
public import Lemmas.Centered

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_vchain_cons {R x : ℚ} {c : VCell} {cs : List VCell}
    (h : vchain R x (c :: cs) = true) :
    x = c.l ∧ c.l < c.r ∧ vchain R c.r cs = true := by
  simp only [vchain, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma Helper_vchain_nil {R x : ℚ} {cs : List VCell} (h : vchain R x cs = true)
    (he : cs = []) : x = R := by
  subst he
  simp [vchain] at h
  exact h

lemma Helper_vchain_le {R x : ℚ} {cs : List VCell} (h : vchain R x cs = true) : x ≤ R := by
  induction cs generalizing x with
  | nil => exact le_of_eq (Helper_vchain_nil h rfl)
  | cons c ts ih =>
    obtain ⟨hx, hlt, htail⟩ := Helper_vchain_cons h
    have hle := ih htail
    linarith

lemma Helper_vchain_bounds {R x : ℚ} {cs : List VCell} (h : vchain R x cs = true) :
    ∀ d ∈ cs, x ≤ d.l ∧ d.l < d.r ∧ d.r ≤ R := by
  induction cs generalizing x with
  | nil =>
    intro d hd
    simp at hd
  | cons c ts ih =>
    obtain ⟨hx, hlt, htail⟩ := Helper_vchain_cons h
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hdts
    · exact ⟨le_of_eq hx, hlt, Helper_vchain_le htail⟩
    · have hd' := ih htail d hdts
      exact ⟨by linarith [hd'.1, hx, hlt], hd'.2.1, hd'.2.2⟩

lemma Helper_vchain_pairwise {R x : ℚ} {cs : List VCell} (h : vchain R x cs = true) :
    cs.Pairwise (fun a b => a.r ≤ b.l) := by
  induction cs generalizing x with
  | nil => exact List.Pairwise.nil
  | cons c ts ih =>
    obtain ⟨hx, hlt, htail⟩ := Helper_vchain_cons h
    refine List.Pairwise.cons ?_ (ih htail)
    intro d hd
    exact (Helper_vchain_bounds htail d hd).1

lemma Helper_vchain_cover {R x : ℚ} {cs : List VCell} (h : vchain R x cs = true)
    (hxR : x < R) :
    ∀ y ∈ Set.Icc (x : ℝ) (R : ℝ), ∃ c ∈ cs, y ∈ Set.Icc (c.l : ℝ) (c.r : ℝ) := by
  induction cs generalizing x with
  | nil =>
    exact absurd (Helper_vchain_nil h rfl) (ne_of_lt hxR)
  | cons c ts ih =>
    obtain ⟨hx, hlt, htail⟩ := Helper_vchain_cons h
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hxcast : (x : ℝ) = (c.l : ℝ) := by exact_mod_cast hx
    by_cases hcR : c.r = R
    · have hcR' : (c.r : ℝ) = (R : ℝ) := by exact_mod_cast hcR
      refine ⟨c, by simp, ?_⟩
      exact ⟨by linarith [hxcast, hy1], by linarith [hy2, hcR']⟩
    · have hltR : c.r < R := lt_of_le_of_ne (Helper_vchain_le htail) hcR
      by_cases hycr : y ≤ (c.r : ℝ)
      · refine ⟨c, by simp, ?_⟩
        exact ⟨by linarith [hxcast, hy1], hycr⟩
      · have hyc : (c.r : ℝ) < y := lt_of_not_ge hycr
        have hyin : y ∈ Set.Icc (c.r : ℝ) (R : ℝ) := ⟨le_of_lt hyc, hy2⟩
        obtain ⟨d, hdts, hyd⟩ := ih htail hltR y hyin
        exact ⟨d, by simp [hdts], hyd⟩

lemma Helper_vcheck_true (B : List Term) (L R : ℚ) (cs : List VCell)
    (h : vcheck B L R cs = true) :
    valid B = true ∧ L < R ∧ vchain R L cs = true ∧ cs.all (vtest B) = true := by
  unfold vcheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

lemma Helper_vtest_pos (B : List Term) (c : VCell) (h : vtest B c = true) : 0 < c.N := by
  unfold vtest at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

lemma Helper_away_true (u : Box) (h : away u = true) : 0 < u.1 ∨ u.2 < 0 := by
  unfold away at h
  exact of_decide_eq_true h

lemma Helper_opp_true (u w : Box) (h : opp u w = true) :
    (u.2 < 0 ∧ 0 < w.1) ∨ (w.2 < 0 ∧ 0 < u.1) := by
  unfold opp at h
  exact of_decide_eq_true h

lemma Helper_away_nonzero (u : Box) (x : ℝ) (h : away u = true) (hx : Inside u x) : x ≠ 0 := by
  rcases Helper_away_true u h with h1 | h2
  · have h1' : (0:ℝ) < (u.1 : ℝ) := by exact_mod_cast h1
    obtain ⟨hx1, hx2⟩ := hx
    linarith
  · have h2' : (u.2 : ℝ) < 0 := by exact_mod_cast h2
    obtain ⟨hx1, hx2⟩ := hx
    linarith

lemma Helper_hits_map (cs : List VCell) :
    (vhits cs).map VCell.toCell = hits (cs.map VCell.toCell) := by
  unfold vhits hits
  rw [List.filter_map (f := VCell.toCell) (p := fun c : Cell => c.flip) (l := cs)]
  rfl

lemma Helper_correct_nonflip (B : List Term) (d : VCell)
    (hv : valid B = true) (hN : 0 < d.N) (hflip : d.flip = false)
    (haway : away (boxN B d.N d.l d.r false) = true) :
    Correct (F B) (VCell.toCell d) := by
  simp only [Correct, VCell.toCell, hflip]
  intro y hy
  have hinside := (encloseN B d.N hN d.l d.r y hv hy).1
  exact Helper_away_nonzero (boxN B d.N d.l d.r false) (F B y) haway hinside

lemma Helper_correct_flip (B : List Term) (d : VCell)
    (hv : valid B = true) (hN : 0 < d.N) (hflip : d.flip = true)
    (hlr : d.l < d.r)
    (hopp : opp (boxN B d.N d.l d.l false) (boxN B d.N d.r d.r false) = true)
    (haway : away (boxN B d.N d.l d.r true) = true) :
    Correct (F B) (VCell.toCell d) := by
  simp only [Correct, VCell.toCell, hflip]
  have hlR : (d.l : ℝ) ≤ (d.r : ℝ) := by exact_mod_cast le_of_lt hlr
  have hu := (encloseN B d.N hN d.l d.l ((d.l : ℚ) : ℝ) hv ⟨le_rfl, le_rfl⟩).1
  have hw := (encloseN B d.N hN d.r d.r ((d.r : ℚ) : ℝ) hv ⟨le_rfl, le_rfl⟩).1
  have hend : F B (d.l : ℝ) * F B (d.r : ℝ) < 0 := by
    rcases Helper_opp_true _ _ hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : ((boxN B d.N d.l d.l false).2 : ℝ) < 0 := by exact_mod_cast h1
      have h2' : (0:ℝ) < ((boxN B d.N d.r d.r false).1 : ℝ) := by exact_mod_cast h2
      have hneg : F B (d.l : ℝ) < 0 := by linarith [hu.2, h1']
      have hpos : 0 < F B (d.r : ℝ) := by linarith [hw.1, h2']
      exact mul_neg_of_neg_of_pos hneg hpos
    · have h1' : ((boxN B d.N d.r d.r false).2 : ℝ) < 0 := by exact_mod_cast h1
      have h2' : (0:ℝ) < ((boxN B d.N d.l d.l false).1 : ℝ) := by exact_mod_cast h2
      have hpos : 0 < F B (d.l : ℝ) := by linarith [hu.1, h2']
      have hneg : F B (d.r : ℝ) < 0 := by linarith [hw.2, h1']
      exact mul_neg_of_pos_of_neg hpos hneg
  have hdne : ∀ y ∈ Closed (VCell.toCell d), deriv (F B) y ≠ 0 := by
    intro y hy
    have hs := (encloseN B d.N hN d.l d.r y hv hy).2
    exact Helper_away_nonzero (boxN B d.N d.l d.r true) (deriv (F B) y) haway hs
  have hcont : Continuous (F B) := (Helper_centered_contDiff B).continuous
  have hroot : ∃ z ∈ Set.Ioo (d.l : ℝ) (d.r : ℝ), F B z = 0 := by
    have hcontOn : ContinuousOn (F B) (Set.Icc (d.l : ℝ) (d.r : ℝ)) := hcont.continuousOn
    rcases mul_neg_iff.mp hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmem : (0:ℝ) ∈ Set.Ioo (F B (d.r : ℝ)) (F B (d.l : ℝ)) := ⟨h2, h1⟩
      have himg := intermediate_value_Ioo' hlR hcontOn hmem
      rcases himg with ⟨z, hz, hz0⟩
      exact ⟨z, hz, hz0⟩
    · have hmem : (0:ℝ) ∈ Set.Ioo (F B (d.l : ℝ)) (F B (d.r : ℝ)) := ⟨h1, h2⟩
      have himg := intermediate_value_Ioo hlR hcontOn hmem
      rcases himg with ⟨z, hz, hz0⟩
      exact ⟨z, hz, hz0⟩
  refine ⟨hend, hdne, ?_⟩
  obtain ⟨z, hzIoo, hz0⟩ := hroot
  have hzclosed : z ∈ Closed (VCell.toCell d) :=
    ⟨le_of_lt hzIoo.1, le_of_lt hzIoo.2⟩
  have hmid : ((mid (VCell.toCell d) : ℚ) : ℝ) = ((d.l : ℝ) + (d.r : ℝ)) / 2 := by
    simp [mid, VCell.toCell]
  have hrad : ((rad (VCell.toCell d) : ℚ) : ℝ) = ((d.r : ℝ) - (d.l : ℝ)) / 2 := by
    simp [rad, VCell.toCell]
  have hradbound : |z - (mid (VCell.toCell d) : ℝ)| ≤ (rad (VCell.toCell d) : ℝ) := by
    rw [hmid, hrad, abs_le]
    constructor <;> linarith [hzIoo.1, hzIoo.2]
  have huniq : ∀ y ∈ Closed (VCell.toCell d), F B y = 0 → y = z := by
    intro y hy hy0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ, hξ0⟩ :=
        exists_deriv_eq_zero hlt (hcont.continuousOn) (by rw [hy0, hz0])
      exact hdne ξ ⟨le_trans hy.1 (le_of_lt hξ.1),
        le_trans (le_of_lt hξ.2) (le_of_lt hzIoo.2)⟩ hξ0
    · obtain ⟨ξ, hξ, hξ0⟩ :=
        exists_deriv_eq_zero hgt (hcont.continuousOn) (by rw [hz0, hy0])
      exact hdne ξ ⟨le_trans (le_of_lt hzIoo.1) (le_of_lt hξ.1),
        le_trans (le_of_lt hξ.2) hy.2⟩ hξ0
  exact ⟨z, hzIoo, hz0, hdne z hzclosed, hradbound, huniq⟩

lemma Helper_vtest_correct (B : List Term) (d : VCell) (hv : valid B = true)
    (hN : 0 < d.N) (hlr : d.l < d.r) (hvt : vtest B d = true) :
    Correct (F B) (VCell.toCell d) := by
  unfold vtest at hvt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvt
  obtain ⟨_, hbody⟩ := hvt
  by_cases hf : d.flip = true
  · have hbody' : (opp (boxN B d.N d.l d.l false) (boxN B d.N d.r d.r false) &&
        away (boxN B d.N d.l d.r true)) = true := by
      simpa [hf] using hbody
    simp only [Bool.and_eq_true] at hbody'
    exact Helper_correct_flip B d hv hN hf hlr hbody'.1 hbody'.2
  · have hf' : d.flip = false := by
      cases hfb : d.flip with
      | false => rfl
      | true => exact absurd hfb hf
    have hbody' : away (boxN B d.N d.l d.r false) = true := by
      simpa [hf'] using hbody
    exact Helper_correct_nonflip B d hv hN hf' hbody'

theorem vrun_sound (B : List Term) (L R : ℚ) (cs out : List VCell)
    (h : vrun B L R cs = some out) :
    valid B = true ∧ (∀ c ∈ cs, 0 < c.N) ∧
      Complete (F B) L R (cs.map VCell.toCell) (out.map VCell.toCell) := by
  unfold vrun at h
  by_cases hvc : vcheck B L R cs = true
  · rw [ite_eq_left hvc] at h
    have hout : out = vhits cs := by
      injection h with h'
      exact h'.symm
    obtain ⟨hvB, hLR, hchain, hall⟩ := Helper_vcheck_true B L R cs hvc
    have hNpos : ∀ c ∈ cs, 0 < c.N := by
      intro c hc
      exact Helper_vtest_pos B c ((List.all_eq_true.mp hall) c hc)
    have hcov : ∀ x ∈ Set.Icc (L : ℝ) (R : ℝ), ∃ c ∈ cs.map VCell.toCell, x ∈ Closed c := by
      intro x hx
      obtain ⟨d, hd, hdx⟩ := Helper_vchain_cover hchain hLR x hx
      exact ⟨VCell.toCell d, List.mem_map.mpr ⟨d, hd, rfl⟩,
        by simpa [Closed, VCell.toCell] using hdx⟩
    refine ⟨hvB, hNpos, ?_⟩
    unfold Complete
    refine ⟨hLR, ?_, ?_, hcov, ?_, ?_, ?_⟩
    · rw [hout, Helper_hits_map]
    · intro c hc
      rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
      have hb := Helper_vchain_bounds hchain d hd
      have hlr : d.l < d.r := hb.2.1
      have hvt : vtest B d = true := (List.all_eq_true.mp hall) d hd
      have hN : 0 < d.N := hNpos d hd
      refine ⟨?_, ?_, Helper_vtest_correct B d hvB hN hlr hvt⟩
      · simpa [VCell.toCell] using hlr
      · intro x hx
        have hx1 : (d.l : ℝ) ≤ x := hx.1
        have hx2 : x ≤ (d.r : ℝ) := hx.2
        constructor
        · have h1 : (L : ℝ) ≤ (d.l : ℝ) := by exact_mod_cast hb.1
          linarith [hx1, h1]
        · have h2 : (d.r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hb.2.2
          linarith [hx2, h2]
    · rw [List.pairwise_map]
      exact Helper_vchain_pairwise hchain
    · intro h0
      have hLin : (L : ℝ) ∈ Set.Icc (L : ℝ) (R : ℝ) :=
        ⟨le_rfl, by exact_mod_cast le_of_lt hLR⟩
      obtain ⟨c, hc, hLc⟩ := hcov (L : ℝ) hLin
      rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
      have hb := Helper_vchain_bounds hchain d hd
      have hvt : vtest B d = true := (List.all_eq_true.mp hall) d hd
      have hcorr := Helper_vtest_correct B d hvB (hNpos d hd) hb.2.1 hvt
      have hLc1 : (d.l : ℝ) ≤ (L : ℝ) := hLc.1
      have hLdl : (d.l : ℝ) = (L : ℝ) := by
        apply le_antisymm
        · exact hLc1
        · exact_mod_cast hb.1
      by_cases hf : d.flip = true
      · simp only [Correct, VCell.toCell, hf] at hcorr
        rw [← hLdl] at h0
        have hz : F B (d.l : ℝ) * F B (d.r : ℝ) = 0 := by rw [h0, zero_mul]
        linarith [hcorr.1]
      · have hf' : d.flip = false := by
          cases hfb : d.flip with
          | false => rfl
          | true => exact absurd hfb hf
        simp only [Correct, VCell.toCell, hf'] at hcorr
        exact hcorr (L : ℝ) hLc h0
    · intro h0
      have hRin : (R : ℝ) ∈ Set.Icc (L : ℝ) (R : ℝ) :=
        ⟨by exact_mod_cast le_of_lt hLR, le_rfl⟩
      obtain ⟨c, hc, hRc⟩ := hcov (R : ℝ) hRin
      rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
      have hb := Helper_vchain_bounds hchain d hd
      have hvt : vtest B d = true := (List.all_eq_true.mp hall) d hd
      have hcorr := Helper_vtest_correct B d hvB (hNpos d hd) hb.2.1 hvt
      have hRc2 : (R : ℝ) ≤ (d.r : ℝ) := hRc.2
      have hRdr : (d.r : ℝ) = (R : ℝ) := by
        apply le_antisymm
        · exact_mod_cast hb.2.2
        · exact hRc2
      by_cases hf : d.flip = true
      · simp only [Correct, VCell.toCell, hf] at hcorr
        rw [← hRdr] at h0
        have hz : F B (d.l : ℝ) * F B (d.r : ℝ) = 0 := by rw [h0, mul_zero]
        linarith [hcorr.1]
      · have hf' : d.flip = false := by
          cases hfb : d.flip with
          | false => rfl
          | true => exact absurd hfb hf
        simp only [Correct, VCell.toCell, hf'] at hcorr
        exact hcorr (R : ℝ) hRc h0
  · rw [ite_eq_right hvc] at h
    cases h

end SQ6
