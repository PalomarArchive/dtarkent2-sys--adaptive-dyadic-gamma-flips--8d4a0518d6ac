module

public import Lemmas.EncloseN

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem material (B : List Term) (c : VCell) (eps : ℚ) (hv : valid B = true) (hN : 0 < c.N)
    (hlr : c.l < c.r) (hlo : -eps < (boxN B c.N c.l c.r false).1)
    (hhi : (boxN B c.N c.l c.r false).2 < eps) :
    ∀ x ∈ Closed c.toCell, |F B x| < (eps : ℝ) := by
  intro x hx
  have hx' : x ∈ Set.Icc (c.l : ℝ) (c.r : ℝ) := by
    simpa [Closed, VCell.toCell] using hx
  have hbox := (encloseN B c.N hN c.l c.r x hv hx').1
  obtain ⟨h1, h2⟩ := hbox
  have hloR : -(eps : ℝ) < ((boxN B c.N c.l c.r false).1 : ℝ) := by exact_mod_cast hlo
  have hhiR : ((boxN B c.N c.l c.r false).2 : ℝ) < (eps : ℝ) := by exact_mod_cast hhi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end SQ6
