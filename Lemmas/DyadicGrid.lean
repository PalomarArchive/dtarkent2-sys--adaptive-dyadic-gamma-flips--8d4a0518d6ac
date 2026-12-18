module

public import Lemmas.DyadicMargin

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open SQ4
namespace SQ6

def errC0 (B : List Term) (L R : ℚ) : ℝ :=
  (B.map fun t => |(t.a:ℝ)| * (2 * bandD t L R)).sum

def errE0 (B : List Term) (L R : ℚ) : ℝ :=
  (B.map fun t => |(t.a:ℝ)| * (bandQ t L R)^2).sum

def errC1 (B : List Term) (L R : ℚ) : ℝ :=
  (B.map fun t => |(t.a:ℝ)| * (bandD t L R * (2 * bandD t L R) + 1/(t.v:ℝ))).sum

def errE1 (B : List Term) (L R : ℚ) : ℝ :=
  (B.map fun t => |(t.a:ℝ)| * (bandD t L R * (bandQ t L R)^2)).sum

def errW (B : List Term) (L R : ℚ) : ℝ :=
  errC0 B L R + errE0 B L R / ((R:ℝ) - (L:ℝ))

lemma Helper_sum_bandErr (B : List Term) (L R : ℚ) (N : ℕ) (l r : ℚ) :
    (B.map fun t => |(t.a:ℝ)| * bandErr t L R N l r).sum
      = errC0 B L R * ((r:ℝ)-(l:ℝ)) + errE0 B L R / (N:ℝ) := by
  induction B with
  | nil => simp [errC0, errE0]
  | cons t ts ih =>
      have h1 : errC0 (t::ts) L R =
          |(t.a:ℝ)| * (2 * bandD t L R) + errC0 ts L R := by simp [errC0]
      have h2 : errE0 (t::ts) L R =
          |(t.a:ℝ)| * (bandQ t L R)^2 + errE0 ts L R := by simp [errE0]
      rw [List.map_cons, List.sum_cons, ih, h1, h2]
      unfold bandErr
      ring

lemma Helper_sum_slopeErr (B : List Term) (L R : ℚ) (N : ℕ) (l r : ℚ) :
    (B.map fun t => |(t.a:ℝ)| *
      (bandD t L R * bandErr t L R N l r + ((r:ℝ)-(l:ℝ))/(t.v:ℝ))).sum
      = errC1 B L R * ((r:ℝ)-(l:ℝ)) + errE1 B L R / (N:ℝ) := by
  induction B with
  | nil => simp [errC1, errE1]
  | cons t ts ih =>
      have h1 : errC1 (t::ts) L R =
          |(t.a:ℝ)| * (bandD t L R * (2 * bandD t L R) + 1/(t.v:ℝ))
            + errC1 ts L R := by simp [errC1]
      have h2 : errE1 (t::ts) L R =
          |(t.a:ℝ)| * (bandD t L R * (bandQ t L R)^2) + errE1 ts L R := by simp [errE1]
      rw [List.map_cons, List.sum_cons, ih, h1, h2]
      unfold bandErr
      ring

lemma Helper_value_err_dyadic (B : List Term) (N : ℕ) (hN : 0 < N) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ)) (hv : valid B = true) :
    |((boxN B N l r false).1 : ℝ) - F B ξ| ≤
        errC0 B L R * ((r:ℝ)-(l:ℝ)) + errE0 B L R / (N:ℝ) ∧
    |((boxN B N l r false).2 : ℝ) - F B ξ| ≤
        errC0 B L R * ((r:ℝ)-(l:ℝ)) + errE0 B L R / (N:ℝ) := by
  have hpos := Helper_valid_pos B hv
  obtain ⟨h1, h2⟩ := Helper_list_err B N hN L R l r ξ hlL hrR hlr hξl hξr hpos
  rw [Helper_sum_bandErr] at h1 h2
  exact ⟨h1, h2⟩

lemma Helper_slope_err_dyadic (B : List Term) (N : ℕ) (hN : 0 < N) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ)) (hv : valid B = true) :
    |((boxN B N l r true).1 : ℝ) - deriv (F B) ξ| ≤
        errC1 B L R * ((r:ℝ)-(l:ℝ)) + errE1 B L R / (N:ℝ) ∧
    |((boxN B N l r true).2 : ℝ) - deriv (F B) ξ| ≤
        errC1 B L R * ((r:ℝ)-(l:ℝ)) + errE1 B L R / (N:ℝ) := by
  have hpos := Helper_valid_pos B hv
  obtain ⟨h1, h2⟩ := Helper_list_slope_err B N hN L R l r ξ hlL hrR hlr hξl hξr hpos
  rw [Helper_sum_slopeErr] at h1 h2
  exact ⟨h1, h2⟩

lemma Helper_value_err_point (B : List Term) (N : ℕ) (hN : 0 < N) (L R l r : ℚ) (ξ : ℝ)
    (hlL : (L:ℝ) ≤ (l:ℝ)) (hrR : (r:ℝ) ≤ (R:ℝ)) (hlr : l ≤ r)
    (hξl : (l:ℝ) ≤ ξ) (hξr : ξ ≤ (r:ℝ)) (hv : valid B = true) (hpt : l = r) :
    |((boxN B N l r false).1 : ℝ) - F B ξ| ≤ errE0 B L R / (N:ℝ) ∧
    |((boxN B N l r false).2 : ℝ) - F B ξ| ≤ errE0 B L R / (N:ℝ) := by
  obtain ⟨h1, h2⟩ := Helper_value_err_dyadic B N hN L R l r ξ hlL hrR hlr hξl hξr hv
  have hz : ((r:ℝ) - (l:ℝ)) = 0 := by
    rw [hpt]; ring
  rw [hz, mul_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

end SQ6
