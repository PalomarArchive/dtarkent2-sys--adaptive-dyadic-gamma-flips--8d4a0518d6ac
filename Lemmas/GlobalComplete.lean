module

public import Lemmas.V3Bound
public import Lemmas.VrunSound

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem global_complete (B : List Term) (L R : ℚ) (cs out : List VCell) (C : ℕ)
    (hv : valid B = true) (hne : B ≠ [])
    (hmass : ∀ p, p ∈ keys B → massAt B p ≠ 0)
    (h : vrun B L R cs = some out) (hC : C = GL3.refined (v3book B))
    (hcount : out.length = C) :
    ∃ z : Fin C → ℝ, Function.Injective z ∧
      (∀ i, F B (z i) = 0 ∧ deriv (F B) (z i) ≠ 0) ∧
      ∀ x : ℝ, F B x = 0 ↔ ∃ i, z i = x := by
  obtain ⟨hvB, hNpos, hcomp⟩ := vrun_sound B L R cs out h
  unfold Complete at hcomp
  obtain ⟨hLR, houtCells, hcorr, hcov, hpw, hLz, hRz⟩ := hcomp
  have houtV : out = vhits cs := by
    unfold vrun at h
    by_cases hvc : vcheck B L R cs = true
    · rw [ite_eq_left hvc] at h
      injection h with h'
      exact h'.symm
    · rw [ite_eq_right hvc] at h
      cases h
  have hpw' : out.Pairwise (fun a b : VCell => a.r ≤ b.l) := by
    rw [houtV]
    apply List.Pairwise.filter
    rw [List.pairwise_map] at hpw
    exact hpw
  let ci : Fin C → VCell := fun i => out.get ⟨i.val, by omega⟩
  have hrootProp : ∀ i : Fin C, ∃ z : ℝ, F B z = 0 ∧ deriv (F B) z ≠ 0 ∧
      z ∈ Set.Ioo ((ci i).l : ℝ) ((ci i).r : ℝ) := by
    intro i
    have hmem : ci i ∈ out := by
      simp [ci]
    have hflipmem : ci i ∈ cs.filter (fun c => c.flip) := by
      have h' : ci i ∈ vhits cs := by rw [← houtV]; exact hmem
      exact h'
    obtain ⟨hcs_mem, hflip⟩ := List.mem_filter.mp hflipmem
    have hmc : VCell.toCell (ci i) ∈ cs.map VCell.toCell :=
      List.mem_map.mpr ⟨ci i, hcs_mem, rfl⟩
    have hcorr_i : Correct (F B) (VCell.toCell (ci i)) := (hcorr _ hmc).2.2
    rw [Correct] at hcorr_i
    split_ifs at hcorr_i with hcond
    · obtain ⟨_, _, z, hz, hz0, hdz, _, _⟩ := hcorr_i
      exact ⟨z, hz0, hdz, hz⟩
    · exact absurd hflip hcond
  let z : Fin C → ℝ := fun i => Classical.choose (hrootProp i)
  have z_spec : ∀ i : Fin C, F B (z i) = 0 ∧ deriv (F B) (z i) ≠ 0 ∧
      z i ∈ Set.Ioo ((ci i).l : ℝ) ((ci i).r : ℝ) := fun i => Classical.choose_spec (hrootProp i)
  have hmono : ∀ i j : Fin C, i < j → z i < z j := by
    intro i j hij
    have hle : (ci i).r ≤ (ci j).l := by
      have h := (List.pairwise_iff_get.mp hpw') ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by exact hij)
      simpa [ci] using h
    have hzi := (z_spec i).2.2
    have hzj := (z_spec j).2.2
    have h3 : ((ci i).r : ℝ) ≤ ((ci j).l : ℝ) := by exact_mod_cast hle
    linarith [hzi.2, hzj.1, h3]
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hij (ne_of_lt (hmono i j hlt))
    · exact absurd hij.symm (ne_of_lt (hmono j i hgt))
  obtain ⟨S, hS, hScard⟩ := v3_zeros_bound B hv hne hmass
  have hScardC : S.card ≤ C := by rw [hC]; exact hScard
  have hTsub : Finset.univ.image z ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact (hS (z i)).mpr (z_spec i).1
  have hTcard : (Finset.univ.image z).card = C := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hSeq : S.card = C := le_antisymm hScardC (by rw [← hTcard]; exact Finset.card_le_card hTsub)
  have hTS : S = Finset.univ.image z := by
    symm
    apply Finset.eq_of_subset_of_card_le hTsub
    rw [hSeq, hTcard]
  refine ⟨z, hinj, fun i => ⟨(z_spec i).1, (z_spec i).2.1⟩, ?_⟩
  intro x
  constructor
  · intro hx
    have hxS : x ∈ S := (hS x).mpr hx
    rw [hTS] at hxS
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxS
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact (z_spec i).1

end SQ6
