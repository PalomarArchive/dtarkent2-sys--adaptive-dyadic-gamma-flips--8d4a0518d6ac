module

public import Lemmas.VrunSound

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem partial_ledger (B : List Term) (L R : ℚ) (cs out sub : List VCell)
    (h : vrun B L R cs = some out) (hsub : ∀ c ∈ sub, c ∈ cs) :
    ∀ x, (∃ c, c ∈ sub ∧ x ∈ Closed c.toCell) →
      (F B x = 0 ↔ ∃ c, c ∈ sub ∧ c.flip = true ∧ x ∈ Closed c.toCell ∧
        ∀ y ∈ Closed c.toCell, F B y = 0 → y = x) := by
  intro x hx
  have hsnd : Complete (F B) L R (cs.map VCell.toCell) (out.map VCell.toCell) :=
    (vrun_sound B L R cs out h).2.2
  unfold Complete at hsnd
  obtain ⟨hLR, hout, hcells, hcov, hpair, hLne, hRne⟩ := hsnd
  constructor
  · intro hfix
    obtain ⟨c0, hc0sub, hxc0⟩ := hx
    have hc0cs : c0 ∈ cs := hsub c0 hc0sub
    have hcell0 : c0.toCell ∈ cs.map VCell.toCell := List.mem_map.mpr ⟨c0, hc0cs, rfl⟩
    have hcorr0 : Correct (F B) c0.toCell := (hcells c0.toCell hcell0).2.2
    cases hb : c0.flip
    · simp only [Correct, VCell.toCell, hb, Bool.false_eq_true, ite_false] at hcorr0
      exact absurd hfix (hcorr0 x hxc0)
    · simp only [Correct, VCell.toCell, hb, ite_true] at hcorr0
      obtain ⟨z, hz, hfz, hdz, hrad, huniq⟩ := hcorr0.2.2
      refine ⟨c0, hc0sub, hb, hxc0, ?_⟩
      have hxz : x = z := huniq x hxc0 hfix
      intro y hy hy0
      exact (huniq y hy hy0).trans hxz.symm
  · rintro ⟨c, hcsub, hcf, hxc, huniq⟩
    have hccs : c ∈ cs := hsub c hcsub
    have hcell : c.toCell ∈ cs.map VCell.toCell := List.mem_map.mpr ⟨c, hccs, rfl⟩
    have hcorr : Correct (F B) c.toCell := (hcells c.toCell hcell).2.2
    simp only [Correct, VCell.toCell, hcf, ite_true] at hcorr
    obtain ⟨z, hz, hfz, hdz, hrad, huniq'⟩ := hcorr.2.2
    have hzcl : z ∈ Closed c.toCell := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    have hzx : z = x := huniq z hzcl hfz
    rw [← hzx]
    exact hfz

end SQ6
