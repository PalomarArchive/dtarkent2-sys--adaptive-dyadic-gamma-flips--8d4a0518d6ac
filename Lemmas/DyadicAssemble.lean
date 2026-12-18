module

public import Lemmas.DyadicGap

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open SQ4
namespace SQ6

def dCov (brs : List (ℕ × ℕ)) (t : ℕ) : Prop :=
  ∃ p ∈ brs, p.1 ≤ t ∧ t < p.2

lemma Helper_exists_k0 (M : ℝ) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k ≥ k0, M < (2:ℝ)^k := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  refine ⟨max 1 n, le_max_left _ _, fun k hk => ?_⟩
  have hnk : n ≤ k := le_trans (le_max_right _ _) hk
  have h1 : (2:ℝ)^n ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hnk
  linarith only [hn, h1]

lemma Helper_gap_conv (a S eps N : ℝ) (heps : 0 < eps) (hN : 0 < N)
    (h : a * S / eps < N) : a * (S / N) < eps := by
  have hcancel : a * (S / N) = (a * S) / N := by ring
  rw [hcancel, div_lt_iff₀ hN]
  have h2 := (div_lt_iff₀ heps).mp h
  rw [mul_comm N eps] at h2
  exact h2

lemma Helper_slope_conv (A Bm S N m : ℝ) (hm : 0 < m) (hN : 0 < N)
    (h : (A * S + Bm) / m < N) : A * (S / N) + Bm / N < m := by
  have h1 : A * S + Bm < m * N := by
    have h2 := (div_lt_iff₀ hm).mp h
    rwa [mul_comm N m] at h2
  have hcancel : A * (S / N) + Bm / N = (A * S + Bm) / N := by ring
  rw [hcancel, div_lt_iff₀ hN]
  exact h1

lemma Helper_dCells_all (B : List Term) (L R : ℚ) (N : ℕ) :
    ∀ (brs : List (ℕ × ℕ)) (lo : ℕ),
    brs.Pairwise (fun p q => p.2 ≤ q.1) →
    (∀ p ∈ brs, p.1 < p.2) → (∀ p ∈ brs, p.2 ≤ N) →
    (∀ p ∈ brs, vtest B (dBrCell L R N p.1 p.2) = true) →
    (∀ t : ℕ, lo ≤ t → t < N → ¬ dCov brs t →
        vtest B ({ l := dG L R N t, r := dG L R N (t + 1), N := N, flip := false } : VCell) = true) →
    ∀ cur : ℕ, lo ≤ cur → cur ≤ N → (∀ p ∈ brs, cur ≤ p.1) →
      (dCells L R N cur brs).all (vtest B) = true := by
  intro brs
  induction brs with
  | nil =>
      intro lo _ _ _ _ hgap cur hlocur hcur _
      rw [List.all_eq_true]
      intro c hc
      simp only [dCells, dUnitCells, List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      have hslt : s < N - cur := List.mem_range.mp hs
      apply hgap (cur + s) (by omega) (by omega)
      intro hcov
      rcases hcov with ⟨p, hp, _⟩
      cases hp
  | cons p rest ih =>
      intro lo hPw hlr hjN hbr hgap cur hlocur hcur hcurle
      obtain ⟨i, j⟩ := p
      obtain ⟨hrel, hPw'⟩ := List.pairwise_cons.mp hPw
      have hij : i < j := hlr (i, j) (by simp)
      have hjN' : j ≤ N := hjN (i, j) (by simp)
      have hcuri : cur ≤ i := hcurle (i, j) (by simp)
      have hlr' : ∀ q ∈ rest, q.1 < q.2 := fun q hq => hlr q (by simp [hq])
      have hjN'' : ∀ q ∈ rest, q.2 ≤ N := fun q hq => hjN q (by simp [hq])
      have hbr' : ∀ q ∈ rest, vtest B (dBrCell L R N q.1 q.2) = true :=
        fun q hq => hbr q (by simp [hq])
      have hcurle' : ∀ q ∈ rest, j ≤ q.1 := fun q hq => hrel q hq
      have hgap' : ∀ t : ℕ, j ≤ t → t < N → ¬ dCov rest t →
          vtest B ({ l := dG L R N t, r := dG L R N (t + 1), N := N, flip := false } : VCell) = true := by
        intro t hjt ht hnc
        apply hgap t (by omega) ht
        intro hc
        rcases hc with ⟨q, hq, h1, h2⟩
        rcases List.mem_cons.mp hq with hqeq | hqrest
        · rw [hqeq] at h1 h2
          change i ≤ t at h1
          change t < j at h2
          omega
        · exact hnc ⟨q, hqrest, h1, h2⟩
      have hih := ih j hPw' hlr' hjN'' hbr' hgap' j le_rfl hjN' hcurle'
      have heq : dCells L R N cur ((i, j) :: rest)
          = dUnitCells L R N cur i ++ ([dBrCell L R N i j] ++ dCells L R N j rest) := by
        simp [dCells]
      rw [heq, List.all_append, Bool.and_eq_true]
      constructor
      · rw [List.all_eq_true]
        intro c hc
        simp only [dUnitCells, List.mem_map] at hc
        rcases hc with ⟨s, hs, rfl⟩
        have hslt : s < i - cur := List.mem_range.mp hs
        have htN : cur + s < N := by omega
        apply hgap (cur + s) (by omega) htN
        intro hcov
        rcases hcov with ⟨q, hq, h1, h2⟩
        rcases List.mem_cons.mp hq with hqeq | hqrest
        · rw [hqeq] at h1
          change i ≤ cur + s at h1
          omega
        · have hqj : j ≤ q.1 := hrel q hqrest
          omega
      · rw [List.all_append]
        simp [hbr (i, j) (by simp), hih]

lemma Helper_dCells_index (L R : ℚ) (N J : ℕ) (hJ : 1 ≤ J) :
    ∀ (brs : List (ℕ × ℕ)),
    brs.Pairwise (fun p q => p.2 ≤ q.1) →
    (∀ p ∈ brs, p.1 < p.2 ∧ p.2 ≤ p.1 + J ∧ p.2 ≤ N) →
    ∀ cur : ℕ, cur ≤ N → (∀ p ∈ brs, cur ≤ p.1) →
    ∀ c ∈ dCells L R N cur brs,
      c.N = N ∧ ∃ i j : ℕ, i < j ∧ j ≤ i + J ∧ j ≤ N ∧
        c.l = dG L R N i ∧ c.r = dG L R N j := by
  intro brs
  induction brs with
  | nil =>
      intro _ _ cur hcur _ c hc
      simp only [dCells, dUnitCells, List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      have hslt : s < N - cur := List.mem_range.mp hs
      refine ⟨rfl, cur + s, cur + s + 1, by omega, by omega, by omega, rfl, rfl⟩
  | cons p rest ih =>
      intro hPw hprop cur hcur hcurle c hc
      obtain ⟨i, j⟩ := p
      obtain ⟨hrel, hPw'⟩ := List.pairwise_cons.mp hPw
      have hpropij : i < j ∧ j ≤ i + J ∧ j ≤ N := hprop (i, j) (by simp)
      have heq : dCells L R N cur ((i, j) :: rest)
          = dUnitCells L R N cur i ++ ([dBrCell L R N i j] ++ dCells L R N j rest) := by
        simp [dCells]
      rw [heq] at hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · simp only [dUnitCells, List.mem_map] at hc1
        rcases hc1 with ⟨s, hs, rfl⟩
        have hslt : s < i - cur := List.mem_range.mp hs
        have hiN : i ≤ N := le_trans (le_of_lt hpropij.1) hpropij.2.2
        refine ⟨rfl, cur + s, cur + s + 1, by omega, by omega, by omega, rfl, rfl⟩
      · rcases List.mem_append.mp hc2 with hc2a | hc2b
        · simp only [List.mem_singleton] at hc2a
          subst hc2a
          refine ⟨rfl, i, j, hpropij.1, hpropij.2.1, hpropij.2.2, rfl, rfl⟩
        · have hprop' : ∀ q ∈ rest, q.1 < q.2 ∧ q.2 ≤ q.1 + J ∧ q.2 ≤ N :=
            fun q hq => hprop q (by simp [hq])
          have hcurle' : ∀ q ∈ rest, j ≤ q.1 := fun q hq => hrel q hq
          have hjN : j ≤ N := hpropij.2.2
          exact ih hPw' hprop' j hjN hcurle' c hc2b

lemma Helper_bracket_order (L R : ℚ) (N K : ℕ) (z z' eps : ℝ)
    (hLR : L < R) (hN : 0 < N) (hK : 0 < K) (heps : 0 < eps)
    (hgap : ((K:ℝ) + 1) * dH L R N < eps)
    (hzL : (L:ℝ) < z - eps) (hzR : z + eps < (R:ℝ))
    (hzL' : (L:ℝ) < z' - eps) (hzR' : z' + eps < (R:ℝ))
    (hsep : 2 * eps < |z - z'|) (hzz : z < z') :
    dJ L R N K z ≤ dI L R N K z' := by
  have hSq : (0:ℚ) < R - L := sub_pos.mpr hLR
  have hSr : (0:ℝ) < (R:ℝ) - (L:ℝ) := by exact_mod_cast hSq
  obtain ⟨-, -, -, -, -, -, hRj, hRj'⟩ :=
    Helper_bracket_geom L R N K z eps hSr hN hK heps hgap hzL hzR
  obtain ⟨-, -, -, -, -, hLi', -, -⟩ :=
    Helper_bracket_geom L R N K z' eps hSr hN hK heps hgap hzL' hzR'
  by_contra hcon
  have hlt : dI L R N K z' < dJ L R N K z := lt_of_not_ge hcon
  have hdGlt : dG L R N (dI L R N K z') < dG L R N (dJ L R N K z) :=
    Helper_dG_lt L R N hSq hN _ _ hlt
  have hx1 : (dG L R N (dI L R N K z') : ℝ) < (dG L R N (dJ L R N K z) : ℝ) := by
    exact_mod_cast hdGlt
  have h1 : z' - ((K:ℝ)+1) * dH L R N ≤ (dG L R N (dI L R N K z') : ℝ) := by
    linarith only [hLi']
  have h2 : (dG L R N (dJ L R N K z) : ℝ) ≤ z + ((K:ℝ)+1) * dH L R N := by
    linarith only [hRj']
  have h3 : z' - z < 2 * (((K:ℝ)+1) * dH L R N) := by linarith only [h1, hx1, h2]
  have h4 : 2 * (((K:ℝ)+1) * dH L R N) < 2 * eps := by linarith only [hgap]
  have h5 : 2 * eps < z' - z := by
    have habs : |z - z'| = z' - z := by
      rw [abs_of_neg (by linarith only [hzz])]
      ring
    rwa [habs] at hsep
  linarith only [h3, h4, h5]

end SQ6
