module

public import Lemmas.DyadicAssemble

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open SQ4
namespace SQ6

theorem dyadic_cert_exists (B : List Term) (L R : ℚ)
    (hv : valid B = true) (hLR : L < R)
    (hL : F B (L : ℝ) ≠ 0) (hR : F B (R : ℝ) ≠ 0)
    (hsimple : ∀ z ∈ Set.Icc (L : ℝ) (R : ℝ), F B z = 0 → deriv (F B) z ≠ 0) :
    ∃ (k0 J : ℕ), 1 ≤ J ∧ ∀ k ≥ k0,
      ∃ (cs out : List VCell), vrun B L R cs = some out ∧
        ∀ c ∈ cs, c.N = 2^k ∧
          ∃ i j : ℕ, i < j ∧ j ≤ i + J ∧ j ≤ 2^k ∧
            c.l = L + (i : ℚ) * (R - L) / ((2^k : ℕ) : ℚ) ∧
            c.r = L + (j : ℚ) * (R - L) / ((2^k : ℕ) : ℚ) := by
  obtain ⟨Zf, eps, m, beta, heps, hbeta0, hZin, hZall, hmpos, hlder, hval, hzeps, hsep, hbetain⟩ :=
    Helper_global_margins B L R hv hLR hL hR hsimple
  have hSq : (0:ℚ) < R - L := sub_pos.mpr hLR
  have hSr : (0:ℝ) < (R:ℝ) - (L:ℝ) := by exact_mod_cast hSq
  have hW0 : 0 ≤ errW B L R := Helper_errW_nonneg B L R hv hSr
  let m' : ℝ := if Zf.Nonempty then m else 1
  have hm' : 0 < m' := by
    simp only [m']
    split_ifs with h
    · exact hmpos h
    · norm_num
  have hlder' : ∀ z ∈ Zf, ∀ y : ℝ, |y - z| ≤ eps →
      m' ≤ |deriv (F B) y| ∧ deriv (F B) y * deriv (F B) z > 0 := by
    intro z hz
    simp only [m']
    split_ifs with h
    · exact hlder z hz
    · exact (h ⟨z, hz⟩).elim
  have hval' : ∀ z ∈ Zf, ∀ y : ℝ, |y - z| ≤ eps →
      m' * |y - z| ≤ |F B y| ∧
      (y < z → F B y * deriv (F B) z < 0) ∧ (z < y → F B y * deriv (F B) z > 0) := by
    intro z hz
    simp only [m']
    split_ifs with h
    · exact hval z hz
    · exact (h ⟨z, hz⟩).elim
  have hfloor_nonneg : 0 ≤ Int.floor (errW B L R / m') := by
    rw [Int.le_floor]
    simpa using div_nonneg hW0 (le_of_lt hm')
  let K : ℕ := (Int.floor (errW B L R / m')).toNat + 1
  have hKge1 : 1 ≤ K := by
    simp only [K]
    omega
  have hKpos : 0 < K := hKge1
  have hKcast : (K:ℝ) = ((Int.floor (errW B L R / m') : ℤ) : ℝ) + 1 := by
    have h1 : ((Int.floor (errW B L R / m')).toNat : ℤ) = Int.floor (errW B L R / m') :=
      Int.toNat_of_nonneg hfloor_nonneg
    have h2 : (((Int.floor (errW B L R / m')).toNat : ℕ) : ℝ) =
        ((Int.floor (errW B L R / m') : ℤ) : ℝ) := by
      rw [← h1]; norm_cast
    simp only [K, Nat.cast_add, Nat.cast_one]
    rw [h2]
  have hKm : errW B L R < (K:ℝ) * m' := by
    have hfl : errW B L R / m' < ((Int.floor (errW B L R / m') : ℤ) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    rw [div_lt_iff₀ hm'] at hfl
    rw [hKcast]
    exact hfl
  have hJge : 1 ≤ 2*K + 2 := by omega
  set S : ℝ := (R:ℝ) - (L:ℝ) with hSdef
  set T1 : ℝ := ((K:ℝ) + 1) * S / eps with hT1def
  set T2 : ℝ := (errC1 B L R * (((2*K + 2 : ℕ) : ℝ) * S) + errE1 B L R) / m' with hT2def
  set T3 : ℝ := errW B L R * S / beta with hT3def
  set M : ℝ := max T1 (max T2 T3) with hMdef
  obtain ⟨k0, hk0ge, hbig⟩ := Helper_exists_k0 M
  refine ⟨k0, 2*K + 2, hJge, fun k hk => ?_⟩
  have hNpos : 0 < 2^k := pow_pos (by norm_num : (0:ℕ) < 2) k
  set N : ℕ := 2^k with hNdef
  have hNpos' : 0 < N := by rw [hNdef]; exact hNpos
  have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos'
  have hNcast : (2:ℝ)^k = (N:ℝ) := by rw [hNdef]; push_cast; rfl
  have hMlt : M < (N:ℝ) := by
    have h := hbig k hk
    rwa [hNcast] at h
  have hT1N : T1 < (N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hMlt
  have hT2N : T2 < (N:ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMlt
  have hT3N : T3 < (N:ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMlt
  have hgapN : ((K:ℝ) + 1) * dH L R N < eps := by
    have h1 := Helper_gap_conv ((K:ℝ)+1) S eps (N:ℝ) heps hNposR (by simpa [hT1def] using hT1N)
    simpa [dH, hSdef] using h1
  have hslN : errC1 B L R * (((2*K + 2 : ℕ):ℝ) * dH L R N) + errE1 B L R / (N:ℝ) < m' := by
    have hT2' : (errC1 B L R * ((2*K + 2 : ℕ):ℝ) * S + errE1 B L R) / m' < (N:ℝ) := by
      simpa [hT2def, mul_assoc] using hT2N
    have h1 := Helper_slope_conv (errC1 B L R * ((2*K + 2 : ℕ):ℝ)) (errE1 B L R) S (N:ℝ) m'
      hm' hNposR hT2'
    have heq : errC1 B L R * ((((2*K + 2 : ℕ)):ℝ) * (S / (N:ℝ))) + errE1 B L R / (N:ℝ)
        = (errC1 B L R * ((2*K + 2 : ℕ):ℝ)) * (S / (N:ℝ)) + errE1 B L R / (N:ℝ) := by ring
    have hdheq : dH L R N = S / (N:ℝ) := by simp [dH, hSdef]
    rw [hdheq, heq]
    exact h1
  have hbetaN : errW B L R * dH L R N < beta := by
    have h1 := Helper_gap_conv (errW B L R) S beta (N:ℝ) hbeta0 hNposR (by simpa [hT3def] using hT3N)
    simpa [dH, hSdef] using h1
  let g : ℝ → ℕ × ℕ := fun z => (dI L R N K z, dJ L R N K z)
  let brs : List (ℕ × ℕ) := (Zf.sort (· ≤ ·)).map g
  let cs : List VCell := dCells L R N 0 brs
  have hmem : ∀ p ∈ brs, ∃ z ∈ Zf, p = g z := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨z, hz, rfl⟩
    exact ⟨z, (Finset.mem_sort (· ≤ ·)).mp hz, rfl⟩
  have hprops : ∀ p ∈ brs, p.1 < p.2 ∧ p.2 ≤ p.1 + (2*K + 2) ∧ p.2 ≤ N := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    have hzL := (hzeps z hz).1
    have hzR := (hzeps z hz).2
    have hg := Helper_bracket_geom L R N K z eps hSr hNpos' hKpos heps hgapN hzL hzR
    obtain ⟨hi1, hij, hji, hjN, -⟩ := hg
    exact ⟨hij, hji, hjN⟩
  have hpair : brs.Pairwise (fun p q => p.2 ≤ q.1) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < (Zf.sort (· ≤ ·)).length := by
      simpa only [brs, List.length_map] using ha
    have hb' : b < (Zf.sort (· ≤ ·)).length := by
      simpa only [brs, List.length_map] using hb
    have hga : brs[a] = g ((Zf.sort (· ≤ ·))[a]) := by
      change ((Zf.sort (· ≤ ·)).map g)[a] = g ((Zf.sort (· ≤ ·))[a])
      exact List.getElem_map g
    have hgb : brs[b] = g ((Zf.sort (· ≤ ·))[b]) := by
      change ((Zf.sort (· ≤ ·)).map g)[b] = g ((Zf.sort (· ≤ ·))[b])
      exact List.getElem_map g
    rw [hga, hgb]
    change dJ L R N K ((Zf.sort (· ≤ ·))[a]) ≤ dI L R N K ((Zf.sort (· ≤ ·))[b])
    have hpw := Finset.pairwise_sort Zf (· ≤ ·)
    have hle : (Zf.sort (· ≤ ·))[a] ≤ (Zf.sort (· ≤ ·))[b] :=
      (List.pairwise_iff_getElem.mp hpw) a b ha' hb' hab
    have hne : (Zf.sort (· ≤ ·))[a] ≠ (Zf.sort (· ≤ ·))[b] := by
      intro heq
      have h := (List.Nodup.getElem_inj_iff (Finset.sort_nodup Zf (· ≤ ·))).mp heq
      omega
    have hlt : (Zf.sort (· ≤ ·))[a] < (Zf.sort (· ≤ ·))[b] := lt_of_le_of_ne hle hne
    have hma : (Zf.sort (· ≤ ·))[a] ∈ Zf :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha')
    have hmb : (Zf.sort (· ≤ ·))[b] ∈ Zf :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hb')
    exact Helper_bracket_order L R N K _ _ eps hLR hNpos' hKpos heps hgapN
      (hzeps _ hma).1 (hzeps _ hma).2 (hzeps _ hmb).1 (hzeps _ hmb).2
      (hsep _ hma _ hmb (ne_of_lt hlt)) hlt
  have hbr : ∀ p ∈ brs, vtest B (dBrCell L R N p.1 p.2) = true := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hmem p hp
    have hzL := (hzeps z hz).1
    have hzR := (hzeps z hz).2
    have h := Helper_bracket_vtest B L R N K z eps m' (errW B L R) hv hLR hNpos' hKpos heps hm'
      hgapN hzL hzR (hlder' z hz) (hval' z hz) rfl hW0 hKm hslN
    simpa [g] using h
  have hgcell : ∀ t : ℕ, 0 ≤ t → t < N → ¬ dCov brs t →
      vtest B ({ l := dG L R N t, r := dG L R N (t + 1), N := N, flip := false } : VCell) = true := by
    intro t _ ht hnc
    have hnotcov : ∀ z ∈ Zf, ¬ (dI L R N K z ≤ t ∧ t < dJ L R N K z) := by
      intro z hz hcon
      apply hnc
      refine ⟨g z, ?_, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨z, (Finset.mem_sort (· ≤ ·)).mpr hz, rfl⟩
      · simpa [g] using hcon.1
      · simpa [g] using hcon.2
    have haway := Helper_gap_vtest B L R N K t Zf eps m' beta (errW B L R) hv hLR hNpos' hKpos heps hm' hbeta0
      hgapN hbetaN rfl hW0 hKm ht hZin hzeps hval' hbetain hnotcov
    have hNdec : decide (0 < N) = true := decide_eq_true hNpos'
    simp [vtest, hNdec, haway]
  have hlr_br : ∀ p ∈ brs, p.1 < p.2 := fun p hp => (hprops p hp).1
  have hjN_br : ∀ p ∈ brs, p.2 ≤ N := fun p hp => (hprops p hp).2.2
  have hvchain : vchain (dG L R N N) (dG L R N 0) (dCells L R N 0 brs) = true :=
    Helper_vchain_cells L R N hSq hNpos' brs hpair hlr_br hjN_br 0 (Nat.zero_le N)
      (fun p _ => Nat.zero_le _)
  have hall : (dCells L R N 0 brs).all (vtest B) = true :=
    Helper_dCells_all B L R N brs 0 hpair hlr_br hjN_br hbr hgcell 0 (Nat.zero_le 0)
      (Nat.zero_le N) (fun p _ => Nat.zero_le _)
  have hGN : dG L R N N = R := Helper_dG_N L R N (by exact_mod_cast (ne_of_gt hNpos'))
  have hG0 : dG L R N 0 = L := Helper_dG_zero L R N
  have hvchain' : vchain R L cs = true := by
    have h := hvchain
    rw [hGN, hG0] at h
    exact h
  have hall' : cs.all (vtest B) = true := hall
  have hcheck : vcheck B L R cs = true := by
    unfold vcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hv, hLR⟩, hvchain'⟩, hall'⟩
  refine ⟨cs, vhits cs, ?_, ?_⟩
  · simp [vrun, hcheck]
  · intro c hc
    have hidx := Helper_dCells_index L R N (2*K + 2) hJge brs hpair
      (fun p hp => hprops p hp) 0 (Nat.zero_le N) (fun p _ => Nat.zero_le _) c
      (by simpa [cs] using hc)
    obtain ⟨hNc, i, j, hij, hji, hjN, hcl, hcr⟩ := hidx
    refine ⟨?_, i, j, hij, hji, ?_, ?_, ?_⟩
    · show c.N = 2^k
      rw [hNc, hNdef]
    · show j ≤ 2^k
      rw [← hNdef]
      exact hjN
    · show c.l = L + (i : ℚ) * (R - L) / ((2^k : ℕ) : ℚ)
      rw [hcl]
      simp only [dG]
      rw [← hNdef]
      rw [mul_div_assoc]
    · show c.r = L + (j : ℚ) * (R - L) / ((2^k : ℕ) : ℚ)
      rw [hcr]
      simp only [dG]
      rw [← hNdef]
      rw [mul_div_assoc]

end SQ6
