module

public import Lemmas.DyadicRoots

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open SQ4
namespace SQ6

lemma Helper_finset_min_pos {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ S, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
      have hs : ∀ i ∈ s, 0 < f i := fun i hi => h i (Finset.mem_insert_of_mem hi)
      obtain ⟨εs, hεspos, hεs⟩ := ih hs
      have ha_pos : 0 < f a := h a (Finset.mem_insert_self a s)
      refine ⟨min (f a) εs, lt_min ha_pos hεspos, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hεs i his)

lemma Helper_root_sep (Zf : Finset ℝ) :
    ∃ sep : ℝ, 0 < sep ∧ ∀ z ∈ Zf, ∀ z' ∈ Zf, z ≠ z' → sep ≤ |z - z'| := by
  classical
  let P : Finset (ℝ × ℝ) := Zf.product Zf
  let g : ℝ × ℝ → ℝ := fun p => if p.1 = p.2 then 1 else |p.1 - p.2|
  have hgpos : ∀ p ∈ P, 0 < g p := by
    intro p hp
    simp only [g]
    split_ifs with heq
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr heq)
  obtain ⟨sep, hseppos, hseple⟩ := Helper_finset_min_pos P g hgpos
  refine ⟨sep, hseppos, ?_⟩
  intro z hz z' hz' hne
  have hmem : (z, z') ∈ P := by
    simp [P, Finset.mem_product, hz, hz']
  have h := hseple (z, z') hmem
  simpa [g, hne] using h

lemma Helper_global_margins (B : List Term) (L R : ℚ) (hv : valid B = true) (hLR : L < R)
    (hL : F B (L:ℝ) ≠ 0) (hR : F B (R:ℝ) ≠ 0)
    (hsimple : ∀ z ∈ Set.Icc (L:ℝ) (R:ℝ), F B z = 0 → deriv (F B) z ≠ 0) :
    ∃ (Zf : Finset ℝ) (eps m beta : ℝ),
      0 < eps ∧ 0 < beta ∧
      (∀ z ∈ Zf, z ∈ Set.Icc (L:ℝ) (R:ℝ) ∧ F B z = 0) ∧
      (∀ z ∈ Set.Icc (L:ℝ) (R:ℝ), F B z = 0 → z ∈ Zf) ∧
      (Zf.Nonempty → 0 < m) ∧
      (∀ z ∈ Zf, ∀ y : ℝ, |y - z| ≤ eps →
          m ≤ |deriv (F B) y| ∧ deriv (F B) y * deriv (F B) z > 0) ∧
      (∀ z ∈ Zf, ∀ x : ℝ, |x - z| ≤ eps →
          m * |x - z| ≤ |F B x| ∧
          (x < z → F B x * deriv (F B) z < 0) ∧
          (z < x → F B x * deriv (F B) z > 0)) ∧
      (∀ z ∈ Zf, (L:ℝ) < z - eps ∧ z + eps < (R:ℝ)) ∧
      (∀ z ∈ Zf, ∀ z' ∈ Zf, z ≠ z' → 2 * eps < |z - z'|) ∧
      (∀ x ∈ Set.Icc (L:ℝ) (R:ℝ), (∀ z ∈ Zf, eps ≤ |x - z|) → beta ≤ |F B x|) := by
  have hLR' : (L:ℝ) < (R:ℝ) := by exact_mod_cast hLR
  obtain ⟨Zf, hZin, hZall⟩ := Helper_root_finset B L R hv hL hR hsimple
  have hinterior : ∀ z ∈ Zf, (L:ℝ) < z ∧ z < (R:ℝ) := by
    intro z hz
    obtain ⟨hzI, hzF⟩ := hZin z hz
    constructor
    · rcases lt_or_eq_of_le hzI.1 with h | h
      · exact h
      · exfalso; rw [← h] at hzF; exact hL hzF
    · rcases lt_or_eq_of_le hzI.2 with h | h
      · exact h
      · exfalso; rw [h] at hzF; exact hR hzF
  obtain ⟨sep, hseppos, hseple⟩ := Helper_root_sep Zf
  have hloc : ∀ z : {x : ℝ // x ∈ Zf}, ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : ℝ, |y - z.1| < ρ →
      |deriv (F B) y - deriv (F B) z.1| < |deriv (F B) z.1| / 2 ∧
      |deriv (F B) z.1| / 2 ≤ |deriv (F B) y| ∧
      deriv (F B) y * deriv (F B) z.1 > 0 := by
    intro z
    obtain ⟨hzI, hzF⟩ := hZin z.1 z.2
    exact Helper_deriv_local B z.1 (hsimple z.1 hzI hzF)
  choose ρ hρpos hρ using hloc
  let r : {x : ℝ // x ∈ Zf} → ℝ := fun z =>
    min (ρ z / 2) (min ((z.1 - (L:ℝ)) / 2) (((R:ℝ) - z.1) / 2))
  have hrpos : ∀ z : {x : ℝ // x ∈ Zf}, 0 < r z := by
    intro z
    have hi := hinterior z.1 z.2
    have h1 : 0 < ρ z / 2 := by linarith [hρpos z]
    have h2 : 0 < (z.1 - (L:ℝ)) / 2 := by linarith [hi.1]
    have h3 : 0 < ((R:ℝ) - z.1) / 2 := by linarith [hi.2]
    simp only [r]
    exact lt_min h1 (lt_min h2 h3)
  obtain ⟨eps1, hε1pos, hε1le⟩ := Helper_finset_min_pos Zf.attach r (fun z _ => hrpos z)
  have heps1_le : ∀ z (hz : z ∈ Zf), eps1 ≤ r ⟨z, hz⟩ := by
    intro z hz
    exact hε1le ⟨z, hz⟩ (by simp)
  let eps : ℝ := min eps1 (sep / 3)
  have hepspos : 0 < eps := lt_min hε1pos (by linarith)
  have heps_le1 : ∀ z (hz : z ∈ Zf), eps ≤ r ⟨z, hz⟩ :=
    fun z hz => le_trans (min_le_left _ _) (heps1_le z hz)
  have heps_le_sep : eps ≤ sep / 3 := min_le_right _ _
  have hrad_rho : ∀ z (hz : z ∈ Zf), eps < ρ ⟨z, hz⟩ := by
    intro z hz
    have h1 : eps ≤ r ⟨z, hz⟩ := heps_le1 z hz
    have h2 : r ⟨z, hz⟩ ≤ ρ ⟨z, hz⟩ / 2 := by simp [r]
    have h3 : ρ ⟨z, hz⟩ / 2 < ρ ⟨z, hz⟩ := by linarith [hρpos ⟨z, hz⟩]
    linarith
  obtain ⟨m, hmpos, hmle⟩ : ∃ m : ℝ, (Zf.Nonempty → 0 < m) ∧
      ∀ z ∈ Zf, m ≤ |deriv (F B) z| / 2 := by
    by_cases hne : Zf.Nonempty
    · obtain ⟨z0, hz0, hmin⟩ := Zf.exists_min_image (fun z => |deriv (F B) z| / 2) hne
      have hzI := (hZin z0 hz0).1
      have hzF := (hZin z0 hz0).2
      have hpos0 : 0 < |deriv (F B) z0| / 2 := by
        have h := abs_pos.mpr (hsimple z0 hzI hzF)
        linarith
      exact ⟨|deriv (F B) z0| / 2, fun _ => hpos0, fun z hz => hmin z hz⟩
    · exact ⟨1, fun h => (hne h).elim, fun z hz => (hne ⟨z, hz⟩).elim⟩
  have hlocal_deriv : ∀ z ∈ Zf, ∀ y : ℝ, |y - z| ≤ eps →
      m ≤ |deriv (F B) y| ∧ deriv (F B) y * deriv (F B) z > 0 := by
    intro z hz y hy
    have h1 : |y - z| < ρ ⟨z, hz⟩ := by
      have h2 := hrad_rho z hz
      linarith
    obtain ⟨_, hlo, hsgn⟩ := hρ ⟨z, hz⟩ y h1
    exact ⟨le_trans (hmle z hz) hlo, hsgn⟩
  have hlocal_val : ∀ z ∈ Zf, ∀ x : ℝ, |x - z| ≤ eps →
      m * |x - z| ≤ |F B x| ∧
      (x < z → F B x * deriv (F B) z < 0) ∧
      (z < x → F B x * deriv (F B) z > 0) := by
    intro z hz x hx
    have hzF : F B z = 0 := (hZin z hz).2
    have h2 := hrad_rho z hz
    have hxlt : |x - z| < ρ ⟨z, hz⟩ := by linarith
    have hder_lo : ∀ y : ℝ, |y - z| < ρ ⟨z, hz⟩ → m ≤ |deriv (F B) y| := by
      intro y hy
      obtain ⟨_, hlo, _⟩ := hρ ⟨z, hz⟩ y hy
      exact le_trans (hmle z hz) hlo
    have hder_sign : ∀ y : ℝ, |y - z| < ρ ⟨z, hz⟩ → deriv (F B) y * deriv (F B) z > 0 := by
      intro y hy
      obtain ⟨_, _, hsgn⟩ := hρ ⟨z, hz⟩ y hy
      exact hsgn
    exact Helper_mvt_value B z x m (ρ ⟨z, hz⟩) hzF hxlt hder_lo hder_sign
  have hclosed_aux : ∀ S : Finset ℝ, IsClosed {x : ℝ | ∀ z ∈ S, eps ≤ |x - z|} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        have h : {x : ℝ | ∀ z ∈ (∅ : Finset ℝ), eps ≤ |x - z|} = Set.univ := by
          ext x; simp
        rw [h]; exact isClosed_univ
    | insert a s ha ih =>
        have hset : {x : ℝ | ∀ z ∈ insert a s, eps ≤ |x - z|}
            = {x : ℝ | eps ≤ |x - a|} ∩ {x : ℝ | ∀ z ∈ s, eps ≤ |x - z|} := by
          ext x
          constructor
          · intro hx
            exact ⟨hx a (Finset.mem_insert_self a s),
              fun z hz => hx z (Finset.mem_insert_of_mem hz)⟩
          · intro hx z hz
            rcases Finset.mem_insert.mp hz with rfl | hzs
            · exact hx.1
            · exact hx.2 z hzs
        rw [hset]
        exact (isClosed_le continuous_const
          ((continuous_id.sub continuous_const).abs)).inter ih
  have hcond_closed : IsClosed {x : ℝ | ∀ z ∈ Zf, eps ≤ |x - z|} := hclosed_aux Zf
  let K : Set ℝ := {x : ℝ | x ∈ Set.Icc (L:ℝ) (R:ℝ) ∧ ∀ z ∈ Zf, eps ≤ |x - z|}
  have hKcomp : IsCompact K := isCompact_Icc.inter_right hcond_closed
  have hLmem : (L:ℝ) ∈ K := by
    constructor
    · exact Set.mem_Icc.mpr ⟨le_refl _, le_of_lt hLR'⟩
    · intro z hz
      have hi : (L:ℝ) < z := (hinterior z hz).1
      have h2 : eps ≤ r ⟨z, hz⟩ := heps_le1 z hz
      have h3 : r ⟨z, hz⟩ ≤ (z - (L:ℝ)) / 2 := by
        simp only [r]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      have h4 : 2 * eps ≤ z - (L:ℝ) := by linarith
      have h5 : |(L:ℝ) - z| = z - (L:ℝ) := by
        rw [abs_of_nonpos (by linarith : (L:ℝ) - z ≤ 0)]
        ring
      rw [h5]
      linarith
  have hKne : K.Nonempty := ⟨(L:ℝ), hLmem⟩
  have hcontAbs : Continuous (fun x : ℝ => |F B x|) :=
    (Helper_centered_contDiff B).continuous.abs
  obtain ⟨x0, hx0K, hx0min⟩ := hKcomp.exists_isMinOn hKne hcontAbs.continuousOn
  have hFx0 : F B x0 ≠ 0 := by
    intro hzero
    have hxZ : x0 ∈ Zf := hZall x0 hx0K.1 hzero
    have h1 := hx0K.2 x0 hxZ
    rw [sub_self, abs_zero] at h1
    linarith
  refine ⟨Zf, eps, m, |F B x0|, hepspos, abs_pos.mpr hFx0, hZin, hZall, hmpos,
    hlocal_deriv, hlocal_val, ?_, ?_, ?_⟩
  · intro z hz
    have hi := hinterior z hz
    have h2 : eps ≤ r ⟨z, hz⟩ := heps_le1 z hz
    have h3 : r ⟨z, hz⟩ ≤ (z - (L:ℝ)) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h4 : r ⟨z, hz⟩ ≤ ((R:ℝ) - z) / 2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    constructor <;> linarith
  · intro z hz z' hz' hne
    have h1 : sep ≤ |z - z'| := hseple z hz z' hz' hne
    have h2 : 2 * eps ≤ 2 * (sep / 3) := by linarith
    linarith
  · intro x hxI hxfar
    exact hx0min ⟨hxI, hxfar⟩

end SQ6
