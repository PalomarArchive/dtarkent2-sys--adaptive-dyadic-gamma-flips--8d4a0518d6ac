module

public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

private def Helper_key (t : Term) : ℚ × ℚ := (t.μ, t.v)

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

private lemma Helper_keys_nonempty (B : List Term) (hne : B ≠ []) :
    0 < (keys B).length := by
  cases B with
  | nil => exact absurd rfl hne
  | cons t rest =>
      have hmem : (t.μ, t.v) ∈ keys (t :: rest) := by
        rw [keys]
        exact List.mem_dedup.mpr (List.mem_map.mpr ⟨t, by simp, rfl⟩)
      exact List.length_pos_of_mem hmem

theorem v3book_reduced (B : List Term) (hv : valid B = true) (hne : B ≠ [])
    (hmass : ∀ p, p ∈ keys B → massAt B p ≠ 0) : GL3.Reduced (v3book B) := by
  unfold GL3.Reduced
  constructor
  · exact Helper_keys_nonempty B hne
  constructor
  · intro i
    constructor
    · have hp : (keys B).get i ∈ keys B := List.get_mem (keys B) i
      have hpos := Helper_key_pos B hv ((keys B).get i) hp
      simpa [v3book] using hpos
    · have hp : (keys B).get i ∈ keys B := List.get_mem (keys B) i
      have hpos := Helper_key_pos B hv ((keys B).get i) hp
      have hposR : 0 < (((keys B).get i).2 : ℝ) := by exact_mod_cast hpos
      have hmassne : ((massAt B ((keys B).get i)) : ℝ) ≠ 0 :=
        Rat.cast_ne_zero.mpr (hmass ((keys B).get i) hp)
      have hsqr : Real.sqrt (2 * Real.pi * (((keys B).get i).2 : ℝ)) ≠ 0 := by
        rw [Real.sqrt_ne_zero']
        positivity
      simp only [v3book]
      exact mul_ne_zero hmassne hsqr
  · simp only [v3book]
    intro i j hij
    have hget : (keys B).get i = (keys B).get j := by
      have h1R : (((keys B).get i).1 : ℝ) = (((keys B).get j).1 : ℝ) := by
        simpa using congrArg Prod.fst hij
      have h2R : (((keys B).get i).2 : ℝ) = (((keys B).get j).2 : ℝ) := by
        simpa using congrArg Prod.snd hij
      have h1 : ((keys B).get i).1 = ((keys B).get j).1 := Rat.cast_inj.mp h1R
      have h2 : ((keys B).get i).2 = ((keys B).get j).2 := Rat.cast_inj.mp h2R
      exact Prod.ext h1 h2
    have hnod : (keys B).Nodup := by
      simpa [keys] using List.nodup_dedup (B.map (fun t => (t.μ, t.v)))
    exact (List.Nodup.get_inj_iff hnod).mp hget

end SQ6
