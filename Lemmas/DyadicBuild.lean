module

public import Lemmas.DyadicGrid

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open SQ4
namespace SQ6

def dH (L R : ℚ) (N : ℕ) : ℝ := ((R : ℝ) - (L : ℝ)) / (N : ℝ)

def dG (L R : ℚ) (N : ℕ) (t : ℕ) : ℚ := L + (t : ℚ) * ((R - L) / (N : ℚ))
def dUnitCells (L R : ℚ) (N : ℕ) (a b : ℕ) : List VCell :=
  (List.range (b - a)).map (fun s =>
    { l := dG L R N (a + s), r := dG L R N (a + s + 1), N := N, flip := false })
def dBrCell (L R : ℚ) (N : ℕ) (i j : ℕ) : VCell :=
  { l := dG L R N i, r := dG L R N j, N := N, flip := true }
def dCells (L R : ℚ) (N : ℕ) : ℕ → List (ℕ × ℕ) → List VCell
  | cur, [] => dUnitCells L R N cur N
  | cur, (i, j) :: rest => dUnitCells L R N cur i ++ dBrCell L R N i j :: dCells L R N j rest

def dU (L R : ℚ) (N : ℕ) (z : ℝ) : ℝ := (z - (L : ℝ)) / dH L R N
def dI (L R : ℚ) (N K : ℕ) (z : ℝ) : ℕ := (Int.floor (dU L R N z) - (K : ℤ)).toNat
def dJ (L R : ℚ) (N K : ℕ) (z : ℝ) : ℕ := (Int.ceil (dU L R N z) + (K : ℤ)).toNat

lemma Helper_dG_cast (L R : ℚ) (N : ℕ) (t : ℕ) :
    ((dG L R N t : ℚ) : ℝ) = (L : ℝ) + (t : ℝ) * dH L R N := by
  unfold dG dH; push_cast; ring

lemma Helper_dG_zero (L R : ℚ) (N : ℕ) : dG L R N 0 = L := by unfold dG; simp

lemma Helper_dG_N (L R : ℚ) (N : ℕ) (hN : (N : ℚ) ≠ 0) : dG L R N N = R := by
  unfold dG; field_simp; ring

lemma Helper_dG_lt (L R : ℚ) (N : ℕ) (hS : 0 < R - L) (hN : 0 < N)
    (a b : ℕ) (hab : a < b) : dG L R N a < dG L R N b := by
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hh : (0 : ℚ) < (R - L) / (N : ℚ) := div_pos hS hNq
  have hba : (0 : ℚ) < (b : ℚ) - (a : ℚ) := by
    have : (a : ℚ) < (b : ℚ) := by exact_mod_cast hab
    linarith
  have hdiff : dG L R N b - dG L R N a = ((b : ℚ) - (a : ℚ)) * ((R - L) / (N : ℚ)) := by
    unfold dG; ring
  nlinarith

lemma Helper_dG_le (L R : ℚ) (N : ℕ) (hS : 0 < R - L) (hN : 0 < N)
    (a b : ℕ) (hab : a ≤ b) : dG L R N a ≤ dG L R N b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (Helper_dG_lt L R N hS hN a b hlt)

lemma Helper_vchain_append {R x q : ℚ} {l1 l2 : List VCell}
    (h1 : vchain q x l1 = true) (h2 : vchain R q l2 = true) :
    vchain R x (l1 ++ l2) = true := by
  induction l1 generalizing x q with
  | nil =>
      have hx : x = q := by simpa [vchain] using h1
      subst hx; exact h2
  | cons c rest ih =>
      simp only [vchain, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨hx, hlt⟩, htail⟩ := h1
      simp only [List.cons_append, vchain, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hx, hlt⟩, ih htail h2⟩

lemma Helper_vchain_unitAux (L R : ℚ) (N : ℕ) (hS : 0 < R - L) (hN : 0 < N) :
    ∀ (n a : ℕ), vchain (dG L R N (a + n)) (dG L R N a)
      ((List.range n).map (fun s : ℕ =>
        ({ l := dG L R N (a + s), r := dG L R N (a + s + 1), N := N, flip := false } : VCell))) = true := by
  intro n
  induction n with
  | zero => intro a; simp [vchain]
  | succ n ih =>
      intro a
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      have hlt : dG L R N a < dG L R N (a + 1) := Helper_dG_lt L R N hS hN a (a+1) (by omega)
      have h := ih (a + 1)
      have hcast : dG L R N ((a + 1) + n) = dG L R N (a + (n + 1)) := by congr 1; omega
      rw [hcast] at h
      have hfun : (fun s : ℕ => ({ l := dG L R N (a + 1 + s), r := dG L R N (a + 1 + s + 1), N := N, flip := false } : VCell))
          = ((fun s : ℕ => ({ l := dG L R N (a + s), r := dG L R N (a + s + 1), N := N, flip := false } : VCell)) ∘ Nat.succ) := by
        funext s
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        have e1 : a + 1 + s = a + (s + 1) := by omega
        rw [e1]
      rw [hfun] at h
      simp only [vchain, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨rfl, hlt⟩, ?_⟩
      exact h

lemma Helper_vchain_unit (L R : ℚ) (N a b : ℕ) (hS : 0 < R - L) (hN : 0 < N) (hab : a ≤ b) :
    vchain (dG L R N b) (dG L R N a) (dUnitCells L R N a b) = true := by
  have h := Helper_vchain_unitAux L R N hS hN (b - a) a
  have hb : a + (b - a) = b := by omega
  rw [hb] at h
  exact h

lemma Helper_vchain_cells (L R : ℚ) (N : ℕ) (hS : 0 < R - L) (hN : 0 < N) :
    ∀ (brs : List (ℕ × ℕ)), brs.Pairwise (fun p q => p.2 ≤ q.1) →
    (∀ p ∈ brs, p.1 < p.2) → (∀ p ∈ brs, p.2 ≤ N) →
    ∀ cur : ℕ, cur ≤ N → (∀ p ∈ brs, cur ≤ p.1) →
      vchain (dG L R N N) (dG L R N cur) (dCells L R N cur brs) = true := by
  intro brs
  induction brs with
  | nil =>
      intro _ _ _ cur hcur _
      simpa [dCells] using Helper_vchain_unit L R N cur N hS hN hcur
  | cons p rest ih =>
      intro hPw hlr hjN cur hcur hcurle
      obtain ⟨i, j⟩ := p
      simp only [List.mem_cons] at hcurle hlr hjN
      have hcuri : cur ≤ i := hcurle (i,j) (Or.inl rfl)
      have hij : i < j := hlr (i,j) (Or.inl rfl)
      have hjNs : j ≤ N := hjN (i,j) (Or.inl rfl)
      have hpw := List.pairwise_cons.mp hPw
      have hrest_pw : rest.Pairwise (fun p q => p.2 ≤ q.1) := hpw.2
      have hrel : ∀ q ∈ rest, j ≤ q.1 := fun q hq => hpw.1 q hq
      have hlr' : ∀ q ∈ rest, q.1 < q.2 := fun q hq => hlr q (Or.inr hq)
      have hjN' : ∀ q ∈ rest, q.2 ≤ N := fun q hq => hjN q (Or.inr hq)
      have hv1 : vchain (dG L R N i) (dG L R N cur) (dUnitCells L R N cur i) = true :=
        Helper_vchain_unit L R N cur i hS hN hcuri
      have hv2 : vchain (dG L R N j) (dG L R N i) [dBrCell L R N i j] = true := by
        have hlt : dG L R N i < dG L R N j := Helper_dG_lt L R N hS hN i j hij
        simp [vchain, dBrCell, hlt]
      have hvA : vchain (dG L R N j) (dG L R N cur)
          (dUnitCells L R N cur i ++ [dBrCell L R N i j]) = true :=
        Helper_vchain_append hv1 hv2
      have hv3 : vchain (dG L R N N) (dG L R N j) (dCells L R N j rest) = true :=
        ih hrest_pw hlr' hjN' j hjNs hrel
      have hvB := Helper_vchain_append hvA hv3
      have heq : dCells L R N cur ((i, j) :: rest)
          = dUnitCells L R N cur i ++ [dBrCell L R N i j] ++ dCells L R N j rest := by
        simp [dCells, List.append_assoc]
      rw [heq]
      exact hvB

lemma Helper_dI_real (L R : ℚ) (N K : ℕ) (z : ℝ)
    (hpos : 0 ≤ Int.floor (dU L R N z) - (K : ℤ)) :
    ((dI L R N K z : ℕ) : ℝ) = ((Int.floor (dU L R N z) : ℤ) : ℝ) - (K : ℝ) := by
  have h1 : ((dI L R N K z : ℕ) : ℤ) = Int.floor (dU L R N z) - (K : ℤ) :=
    Int.toNat_of_nonneg hpos
  have h2 : ((dI L R N K z : ℕ) : ℝ) = ((Int.floor (dU L R N z) - (K : ℤ) : ℤ) : ℝ) := by
    rw [← h1]; norm_cast
  rw [h2]; push_cast; ring

lemma Helper_dJ_real (L R : ℚ) (N K : ℕ) (z : ℝ)
    (hpos : 0 ≤ Int.ceil (dU L R N z) + (K : ℤ)) :
    ((dJ L R N K z : ℕ) : ℝ) = ((Int.ceil (dU L R N z) : ℤ) : ℝ) + (K : ℝ) := by
  have h1 : ((dJ L R N K z : ℕ) : ℤ) = Int.ceil (dU L R N z) + (K : ℤ) :=
    Int.toNat_of_nonneg hpos
  have h2 : ((dJ L R N K z : ℕ) : ℝ) = ((Int.ceil (dU L R N z) + (K : ℤ) : ℤ) : ℝ) := by
    rw [← h1]; norm_cast
  rw [h2]; push_cast; ring

lemma Helper_bracket_geom (L R : ℚ) (N K : ℕ) (z eps : ℝ)
    (hS : (0:ℝ) < (R:ℝ) - (L:ℝ)) (hN : 0 < N) (hK : 0 < K)
    (heps : (0:ℝ) < eps)
    (hgap : ((K:ℝ) + 1) * dH L R N < eps)
    (hzL : (L:ℝ) < z - eps) (hzR : z + eps < (R:ℝ)) :
    1 ≤ dI L R N K z ∧ dI L R N K z < dJ L R N K z ∧
    dJ L R N K z ≤ dI L R N K z + (2*K + 2) ∧ dJ L R N K z ≤ N ∧
    (K:ℝ) * dH L R N ≤ z - (dG L R N (dI L R N K z) : ℝ) ∧
      z - (dG L R N (dI L R N K z) : ℝ) ≤ ((K:ℝ)+1) * dH L R N ∧
    (K:ℝ) * dH L R N ≤ (dG L R N (dJ L R N K z) : ℝ) - z ∧
      (dG L R N (dJ L R N K z) : ℝ) - z ≤ ((K:ℝ)+1) * dH L R N := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hh : 0 < dH L R N := div_pos hS hNpos
  have hNh : (N:ℝ) * dH L R N = (R:ℝ) - (L:ℝ) := by
    unfold dH; field_simp
  set u : ℝ := dU L R N z with hu
  have hu' : u = (z - (L:ℝ)) / dH L R N := by rw [hu]; rfl
  have hulow : (K:ℝ) + 1 < u := by
    rw [hu']; rw [lt_div_iff₀ hh]; linarith
  have huhi : u < (N:ℝ) - ((K:ℝ)+1) := by
    rw [hu']; rw [div_lt_iff₀ hh]
    have hrhs : ((N:ℝ) - ((K:ℝ)+1)) * dH L R N = ((R:ℝ) - (L:ℝ)) - ((K:ℝ)+1) * dH L R N := by
      rw [sub_mul, hNh]
    rw [hrhs]; linarith
  have hfloor_ge : ((K:ℤ) + 1) ≤ Int.floor u := by
    rw [Int.le_floor]; push_cast; linarith
  have hceil_lt : Int.ceil u < (N:ℤ) - (K:ℤ) := by
    have hc : (Int.ceil u : ℝ) < u + 1 := Int.ceil_lt_add_one u
    have h1 : ((Int.ceil u : ℤ) : ℝ) < (((N:ℤ) - (K:ℤ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h1
  have hflce : Int.floor u ≤ Int.ceil u := Int.floor_le_ceil u
  have hcefl : Int.ceil u ≤ Int.floor u + 1 := by
    rw [Int.ceil_le]
    have h := Int.lt_floor_add_one u
    push_cast; linarith
  have hiz : 0 ≤ Int.floor u - (K:ℤ) := by omega
  have hjz : 0 ≤ Int.ceil u + (K:ℤ) := by omega
  have hIreal := Helper_dI_real L R N K z hiz
  have hJreal := Helper_dJ_real L R N K z hjz
  have hIcast : ((dI L R N K z : ℕ) : ℤ) = Int.floor u - (K:ℤ) := Int.toNat_of_nonneg hiz
  have hJcast : ((dJ L R N K z : ℕ) : ℤ) = Int.ceil u + (K:ℤ) := Int.toNat_of_nonneg hjz
  have hfloor_le_u : ((Int.floor u : ℤ) : ℝ) ≤ u := Int.floor_le u
  have hceil_ge_u : u ≤ ((Int.ceil u : ℤ) : ℝ) := Int.le_ceil u
  have hfloor_lt : u < ((Int.floor u : ℤ) : ℝ) + 1 := Int.lt_floor_add_one u
  have hceil_lt2 : ((Int.ceil u : ℤ) : ℝ) < u + 1 := Int.ceil_lt_add_one u
  have hmul1 : (((Int.floor u : ℤ) : ℝ)) * dH L R N ≤ z - (L:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hfloor_le_u (le_of_lt hh)
    have hc : ((z - (L:ℝ)) / dH L R N) * dH L R N = z - (L:ℝ) := by field_simp
    rw [hu', hc] at h
    exact h
  have hmul2 : z - (L:ℝ) < (((Int.floor u : ℤ) : ℝ) + 1) * dH L R N := by
    have h : (z - (L:ℝ)) / dH L R N < ((Int.floor u : ℤ) : ℝ) + 1 := by
      rw [← hu']; exact hfloor_lt
    exact (div_lt_iff₀ hh).mp h
  have hmul3 : z - (L:ℝ) ≤ (((Int.ceil u : ℤ) : ℝ)) * dH L R N := by
    have h := mul_le_mul_of_nonneg_right hceil_ge_u (le_of_lt hh)
    have hc : ((z - (L:ℝ)) / dH L R N) * dH L R N = z - (L:ℝ) := by field_simp
    rw [hu', hc] at h
    exact h
  have hmul4 : (((Int.ceil u : ℤ) : ℝ)) * dH L R N < z - (L:ℝ) + dH L R N := by
    have h : ((Int.ceil u : ℤ) : ℝ) < (z - (L:ℝ)) / dH L R N + 1 := by
      rw [← hu']; exact hceil_lt2
    have h2 := mul_lt_mul_of_pos_right h hh
    have hc : ((z - (L:ℝ)) / dH L R N + 1) * dH L R N = (z - (L:ℝ)) + dH L R N := by field_simp
    rw [hc] at h2
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have : ((dI L R N K z : ℕ) : ℤ) < ((dJ L R N K z : ℕ) : ℤ) := by rw [hIcast, hJcast]; omega
    omega
  · have : ((dJ L R N K z : ℕ) : ℤ) ≤ ((dI L R N K z : ℕ) : ℤ) + ((2*K + 2 : ℕ) : ℤ) := by
      rw [hIcast, hJcast]; push_cast; omega
    omega
  · have : ((dJ L R N K z : ℕ) : ℤ) ≤ (N:ℤ) := by rw [hJcast]; omega
    omega
  · rw [Helper_dG_cast, hIreal]
    have h : (((Int.floor u : ℤ) : ℝ) - (K:ℝ)) * dH L R N
        = ((Int.floor u : ℤ) : ℝ) * dH L R N - (K:ℝ)*dH L R N := by ring
    rw [h]
    nlinarith [hmul1]
  · rw [Helper_dG_cast, hIreal]
    have h : (((Int.floor u : ℤ) : ℝ) - (K:ℝ)) * dH L R N
        = ((Int.floor u : ℤ) : ℝ) * dH L R N - (K:ℝ)*dH L R N := by ring
    rw [h]
    nlinarith [hmul2]
  · rw [Helper_dG_cast, hJreal]
    have h : (((Int.ceil u : ℤ) : ℝ) + (K:ℝ)) * dH L R N
        = ((Int.ceil u : ℤ) : ℝ) * dH L R N + (K:ℝ)*dH L R N := by ring
    rw [h]
    nlinarith [hmul3]
  · rw [Helper_dG_cast, hJreal]
    have h : (((Int.ceil u : ℤ) : ℝ) + (K:ℝ)) * dH L R N
        = ((Int.ceil u : ℤ) : ℝ) * dH L R N + (K:ℝ)*dH L R N := by ring
    rw [h]
    nlinarith [hmul4]

end SQ6
