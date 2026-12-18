module

public import Lemmas.V3B

@[expose] public section

noncomputable section
open SQ4
open scoped Classical
open GL3 Finset

theorem gl_certificate {n : ℕ} (B : Book n) {t s : ℝ} {d : ℕ} (hn : Next B t s) (hc : Cert B t d) : ∃ z, Total (H B s) z ∧ z ≤ d := by
  obtain ⟨rs,rfl,hc⟩ := hc
  have hp := sub_pos.mpr hn.1
  have step := gl_tilt B t (t-s) hp
  have aux (l : List ℝ) (L : ℕ) (hc' : Cap (tilt B t (t-s) l) Set.univ L) : Cap (tilt B t (t-s) []) Set.univ (L+l.length) := by
    induction l generalizing L with
    | nil => simpa using hc'
    | cons a l ih =>
      rw [List.length_cons, show L+(l.length+1) = L+1+l.length by omega]
      apply ih
      apply gl_conjugate (a := a) hp (step l).1
      rwa [funext ((step l).2.2 a)]
  have h0 : Cap (tilt B t (t-s) rs) Set.univ 0 := by
    intro q w hw
    have he : q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hc _ hp x (by simpa using (hw x hx).2.2 0 (hw x hx).2.1)
    simp [he]
  have hu := aux rs 0 h0
  rw [zero_add] at hu
  apply gl_extract
  rw [gl_transport B hn]
  have h1 : ContDiff ℝ ⊤ (p (t-s)) := by unfold p; fun_prop
  have hnz (x : ℝ) : p (t-s) x ≠ 0 := by unfold p; positivity
  have hinv : ContDiff ℝ ⊤ (fun x => (p (t-s) x)⁻¹) := h1.inv hnz
  apply gl_multiplier (h1.mul (step []).1) hinv
  simpa only [← mul_assoc,inv_mul_cancel₀ (hnz _),one_mul] using hu

theorem gl_induction {n : ℕ} (B : Book n) (hr : Reduced B) : ∃ z, Total (G B) z ∧ z ≤ refined B := by
  let S (s : ℝ) := (univ.image B.v).filter fun t => s < t
  let F (s : ℝ) := (lower B).filter fun t => s < t
  have aux (k : ℕ) (s : ℝ) (he : (S s).card = k) (hn : (S s).Nonempty) : ∃ z, Total (H B s) z ∧ z ≤ V B + 2 * ∑ t ∈ F s, D B t := by
    induction k using Nat.strong_induction_on generalizing s with
    | h k ih =>
      let t := (S s).min' hn
      obtain ⟨ht,hst⟩ := mem_filter.mp ((S s).min'_mem hn)
      obtain ⟨i,_,hi⟩ := mem_image.mp ht
      have hnxt : Next B t s := ⟨hst,⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,fun j hj => (S s).min'_le _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j),hj⟩)⟩
      by_cases hm : ∀ j, B.v j ≤ t
      · obtain ⟨a,ha,hle⟩ := gl_certificate B hnxt (gl_pure B hr hnxt.2.1 hm)
        exact ⟨a,ha,hle.trans (Nat.le_add_right _ _)⟩
      push Not at hm
      obtain ⟨j,hj⟩ := hm
      have hlt : (S t).card < k := by
        rw [← he]
        apply card_lt_card
        refine ⟨fun u hu => ?_,fun hh => ?_⟩
        · obtain ⟨hu1,hu2⟩ := mem_filter.mp hu
          exact mem_filter.mpr ⟨hu1,lt_trans hst hu2⟩
        · exact (lt_irrefl t) (mem_filter.mp (hh ((S s).min'_mem hn))).2
      obtain ⟨a,ha,hle⟩ := ih _ hlt t rfl ⟨B.v j,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hj⟩⟩
      obtain ⟨b,hb,hb'⟩ := gl_certificate B hnxt (gl_mixed B t ha)
      have heq : F s = insert t (F t) := by
        ext u
        simp only [F,mem_insert,mem_filter]
        constructor
        · rintro ⟨hu,hsu⟩
          have htu : t ≤ u := (S s).min'_le _ (mem_filter.mpr ⟨(mem_filter.mp hu).1,hsu⟩)
          exact htu.eq_or_lt.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨hu,h⟩)
        · rintro (rfl|⟨hu,h⟩)
          · exact ⟨mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,hi⟩,⟨j,hj⟩⟩,hst⟩
          · exact ⟨hu,lt_trans hst h⟩
      refine ⟨b,hb,?_⟩
      rw [heq,sum_insert (by simp [F])]
      omega
  have h0 : F 0 = lower B := by
    apply filter_true_of_mem
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact (hr.2.1 i).1
  let i : Fin n := ⟨0,hr.1⟩
  have a := aux _ 0 rfl ⟨B.v i,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),(hr.2.1 i).1⟩⟩
  rwa [gl_H_zero B hr,h0] at a

theorem gl_edges {n : ℕ} (B : Book n) (h : Reduced B) : V B < (wide B).card := by
  classical
  obtain ⟨a,_,ha⟩ := univ.exists_max_image B.v ⟨⟨0,h.1⟩,mem_univ _⟩
  obtain ⟨m,hm,hmax⟩ := (wide B).exists_max_image B.μ ⟨a,mem_filter.mpr ⟨mem_univ _, fun j => ha j (mem_univ _)⟩⟩
  have inj : Set.InjOn B.μ ↑(wide B) := by
    intro i hi j hj he
    apply h.2.2
    exact Prod.ext he (le_antisymm ((mem_filter.mp hj).2 i) ((mem_filter.mp hi).2 j))
  unfold V
  apply lt_of_le_of_lt _ (card_erase_lt_of_mem hm)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨i,j⟩ hij
    obtain ⟨hp,hlt,_⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    have hi' : B.μ i < B.μ m := lt_of_lt_of_le hlt (hmax j hj)
    exact mem_erase.mpr ⟨ne_of_apply_ne B.μ hi'.ne,hi⟩
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl (he : i = k)
    subst k
    obtain ⟨hp,h1,_,hn⟩ := mem_filter.mp hij
    obtain ⟨hq,h2,_,hm'⟩ := mem_filter.mp hkl
    have hj := (mem_product.mp hp).2
    have hl := (mem_product.mp hq).2
    exact Prod.ext rfl (inj hj hl (le_antisymm (le_of_not_gt fun h' => hn ⟨l,hl,h2,h'⟩) (le_of_not_gt fun h' => hm' ⟨j,hj,h1,h'⟩))) 

theorem gl_fibers {n : ℕ} (B : GL3.Book n) : GL3.refined B ≤ GL3.budget B ∧ (GL3.refined B = GL3.budget B → ∀ i, i ∉ GL3.wide B → B.b i * GL3.H B (B.v i) (B.μ i) < 0) := by
  let T := Finset.univ \ wide B
  let S := T.filter (fun i => B.b i * H B (B.v i) (B.μ i) < 0)
  have ht (i : Fin n) : i ∈ T ↔ B.v i ∈ lower B := by
    simp [T,wide,lower, Finset.mem_image, show (∃ j, B.v j = B.v i) from ⟨i,rfl⟩]
  have he : (∑ t ∈ lower B, D B t) = S.card := by
    have hm : ∀ i ∈ S, B.v i ∈ lower B := fun i hi => (ht i).mp (Finset.mem_filter.mp hi).1
    have hs := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
    simp only [Finset.sum_const, smul_eq_mul,mul_one] at hs
    rw [← hs]
    apply Finset.sum_congr rfl
    intro t htl
    unfold D
    apply congrArg Finset.card
    ext i
    by_cases e : B.v i = t
    · have hi := (ht i).mpr (e.symm ▸ htl)
      simp [S,hi,e]
    · simp [e]
  have hc : T.card = n - (wide B).card := by simp [T,Finset.card_sdiff_of_subset]
  have hst : S ⊆ T := Finset.filter_subset _ _
  have hle := Finset.card_le_card hst
  unfold refined budget
  rw [he]
  refine ⟨by omega, ?_⟩
  intro heq i hi
  have hEq : S = T := Finset.eq_of_subset_of_card_le hst (by omega)
  have hm : i ∈ S := by rw [hEq]; simp [T,hi]
  exact (Finset.mem_filter.mp hm).2

theorem gl_bounds (n : ℕ) (B : Book n) (hr : Reduced B) : Bounds B := by
  obtain ⟨z,ht,hz⟩ := gl_induction B hr
  have hv := gl_edges B hr
  have hn : (wide B).card ≤ n := by simpa using Finset.card_le_univ (wide B)
  exact ⟨z,ht,hz,(gl_fibers B).1,by unfold budget; omega,by omega⟩
