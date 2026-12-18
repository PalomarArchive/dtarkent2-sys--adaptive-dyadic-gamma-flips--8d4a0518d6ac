module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

private def Helper_key (t : Term) : ℚ × ℚ := (t.μ, t.v)

private def Helper_E (x : ℝ) (p : ℚ × ℚ) : ℝ :=
  Real.exp (-((x - (p.1 : ℝ))^2) / (2 * (p.2 : ℝ)))

private lemma Helper_sum_map_get {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  rw [← List.sum_ofFn]
  congr 1
  rw [← List.ofFn_getElem_eq_map l f]
  simp [List.get_eq_getElem]

private lemma Helper_filter_sum_cast (B : List Term) (P : Term → Bool) :
    ((B.filter P).map (fun t => (t.a : ℝ))).sum =
      ∑ j : Fin B.length, if P (B.get j) = true then ((B.get j).a : ℝ) else 0 := by
  induction B with
  | nil => simp
  | cons t rest ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.get_cons_zero]
      rw [List.filter_cons]
      by_cases h : P t = true
      · simp [h, List.sum_cons, ih]
      · simp [h, ih]

private lemma Helper_massAt_eq (B : List Term) (p : ℚ × ℚ) :
    (massAt B p : ℝ) =
      ∑ j : Fin B.length,
        if ((B.get j).μ, (B.get j).v) = p then ((B.get j).a : ℝ) else 0 := by
  unfold massAt
  push_cast
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [Helper_filter_sum_cast B (fun t => decide ((t.μ, t.v) = p))]
  apply Finset.sum_congr rfl
  intro j _
  simp

private lemma Helper_key_pos (B : List Term) (hv : valid B = true) (p : ℚ × ℚ)
    (hp : p ∈ keys B) : 0 < p.2 := by
  have hv' : B.all (fun t => decide (0 < t.v)) = true := by simpa [valid] using hv
  obtain ⟨t, htB, htp⟩ : ∃ t ∈ B, (t.μ, t.v) = p := by
    simpa [keys] using hp
  have hall := List.all_eq_true.mp hv'
  have htv : decide (0 < t.v) = true := hall t htB
  have hpos : 0 < t.v := of_decide_eq_true htv
  rw [← htp]
  simpa using hpos

private lemma Helper_gexp_eq (B : List Term) (hv : valid B = true) (p : ℚ × ℚ)
    (hp : p ∈ keys B) (x : ℝ) :
    (massAt B p : ℝ) * Real.sqrt (2 * Real.pi * (p.2 : ℝ)) *
      GL3.p (p.2 : ℝ) (x - (p.1 : ℝ)) = (massAt B p : ℝ) * Helper_E x p := by
  have hposq := Helper_key_pos B hv p hp
  have hpos : 0 < (p.2 : ℝ) := by exact_mod_cast hposq
  have hsqrt : Real.sqrt (2 * Real.pi * (p.2 : ℝ)) ≠ 0 := by
    rw [Real.sqrt_ne_zero']
    positivity
  unfold GL3.p Helper_E
  field_simp [hsqrt]

private lemma Helper_F_fiber (B : List Term) (x : ℝ) :
    F B x = ∑ p ∈ (keys B).toFinset, (massAt B p : ℝ) * Helper_E x p := by
  have hF : F B x = ∑ j : Fin B.length,
      ((B.get j).a : ℝ) * Helper_E x (Helper_key (B.get j)) := by
    have h : F B x = (B.map (fun t => (t.a : ℝ) * Helper_E x (Helper_key t))).sum := by
      simp [F, Helper_key, Helper_E]
    rw [h, Helper_sum_map_get]
  rw [hF]
  symm
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin B.length)),
      Helper_key (B.get j) ∈ (keys B).toFinset := by
    intro j _
    rw [List.mem_toFinset]
    simp only [keys]
    rw [List.mem_dedup, List.mem_map]
    exact ⟨B.get j, List.get_mem B j, rfl⟩
  have hinner : ∀ p ∈ (keys B).toFinset,
      ∑ j ∈ (Finset.univ : Finset (Fin B.length)).filter
          (fun j => Helper_key (B.get j) = p),
        ((B.get j).a : ℝ) * Helper_E x (Helper_key (B.get j))
      = (massAt B p : ℝ) * Helper_E x p := by
    intro p hp
    have hstep : ∀ j ∈ (Finset.univ : Finset (Fin B.length)).filter
        (fun j => Helper_key (B.get j) = p),
        ((B.get j).a : ℝ) * Helper_E x (Helper_key (B.get j))
          = ((B.get j).a : ℝ) * Helper_E x p := by
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
    congr 1
    rw [Helper_massAt_eq B p]
    rw [Finset.sum_filter]
    simp [Helper_key]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  calc ∑ p ∈ (keys B).toFinset, (massAt B p : ℝ) * Helper_E x p
      = ∑ p ∈ (keys B).toFinset,
          ∑ j ∈ (Finset.univ : Finset (Fin B.length)).filter
              (fun j => Helper_key (B.get j) = p),
            ((B.get j).a : ℝ) * Helper_E x (Helper_key (B.get j)) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (hinner p hp).symm
    _ = ∑ j ∈ (Finset.univ : Finset (Fin B.length)),
          ((B.get j).a : ℝ) * Helper_E x (Helper_key (B.get j)) := by
        rw [Finset.sum_fiberwise_of_maps_to hmaps]
    _ = ∑ j : Fin B.length,
          ((B.get j).a : ℝ) * Helper_E x (Helper_key (B.get j)) := by
        simp

theorem v3book_eq (B : List Term) (hv : valid B = true) (x : ℝ) :
    GL3.G (v3book B) x = F B x := by
  have hG : GL3.G (v3book B) x =
      ∑ i : Fin (keys B).length,
        (massAt B ((keys B).get i) : ℝ) * Helper_E x ((keys B).get i) := by
    unfold GL3.G
    apply Finset.sum_congr rfl
    intro i _
    simpa [v3book] using
      Helper_gexp_eq B hv ((keys B).get i) (List.get_mem (keys B) i) x
  rw [hG]
  have hnod : (keys B).Nodup := by
    simpa [keys] using List.nodup_dedup (B.map (fun t => (t.μ, t.v)))
  calc ∑ i : Fin (keys B).length,
        (massAt B ((keys B).get i) : ℝ) * Helper_E x ((keys B).get i)
      = ((keys B).map (fun p => (massAt B p : ℝ) * Helper_E x p)).sum := by
        rw [Helper_sum_map_get]
    _ = ∑ p ∈ (keys B).toFinset, (massAt B p : ℝ) * Helper_E x p := by
        rw [List.sum_toFinset (fun p => (massAt B p : ℝ) * Helper_E x p) hnod]
    _ = F B x := (Helper_F_fiber B x).symm

end SQ6
