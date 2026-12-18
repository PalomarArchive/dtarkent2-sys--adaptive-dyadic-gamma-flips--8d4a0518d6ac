module

public import Lemmas.V3C
public import Lemmas.V3BookEq
public import Lemmas.V3BookReduced

@[expose] public section

set_option autoImplicit false
noncomputable section

open SQ4
namespace SQ6

theorem v3_zeros_bound (B : List Term) (hv : valid B = true) (hne : B ≠ [])
    (hmass : ∀ p, p ∈ keys B → massAt B p ≠ 0) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ F B x = 0) ∧ S.card ≤ GL3.refined (v3book B) := by
  have hr := v3book_reduced B hv hne hmass
  obtain ⟨z, htot, hzle⟩ := gl_induction (v3book B) hr
  obtain ⟨s, k, hs, hk, hsum⟩ := htot
  refine ⟨s, ?_, ?_⟩
  · intro x
    rw [hs x, v3book_eq B hv x]
  · have hcard : s.card ≤ ∑ x ∈ s, k x :=
      calc s.card = ∑ x ∈ s, 1 := by simp
        _ ≤ ∑ x ∈ s, k x := Finset.sum_le_sum fun x hx => (hk x hx).1
    omega

end SQ6
