module

public import Lemmas.Defs

@[expose] public section

noncomputable section
open SQ4
open scoped Classical
open MeasureTheory Filter Topology Finset

namespace GL3
section
variable {n : ℕ} (B : Book n)
def Cap (f : ℝ → ℝ) (I : Set ℝ) (L : ℕ) : Prop := ∀ (s : Finset ℝ) (w : ℝ → ℕ), (∀ x ∈ s, x ∈ I ∧ 0 < w x ∧ ∀ j < w x, iteratedDeriv j f x = 0) → (∑ x ∈ s, w x) ≤ L
def herm : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | k+2, z => z * herm (k+1) z - ((k:ℝ)+1) * herm k z
def fac (rs : List ℝ) (y : ℝ) := (rs.map (fun a => y-a)).prod
def fiber (t : ℝ) := Finset.univ.filter (fun i => B.v i = t)
def tilt (t h : ℝ) (rs : List ℝ) (x : ℝ) := (∫ y : ℝ, Real.exp (x*y/h-y^2/(2*h)) * fac rs y * H B t y) + ∑ i ∈ fiber B t, B.b i * Real.exp (x*B.μ i/h-(B.μ i)^2/(2*h)) * fac rs (B.μ i)
def Next (t s : ℝ) : Prop := s < t ∧ (fiber B t).Nonempty ∧ ∀ i, s < B.v i → t ≤ B.v i
def Cert (t : ℝ) (d : ℕ) : Prop := ∃ rs : List ℝ, rs.length = d ∧ ∀ h : ℝ, 0 < h → ∀ x, tilt B t h rs x ≠ 0
def budget := V B + 2 * (n - (wide B).card)
def OrderAt (f : ℝ → ℝ) (x : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ (∀ j < k, iteratedDeriv j f x = 0) ∧ iteratedDeriv k f x ≠ 0
def Total (f : ℝ → ℝ) (z : ℕ) : Prop :=
  ∃ (s : Finset ℝ) (k : ℝ → ℕ), (∀ x, x ∈ s ↔ f x = 0) ∧
    (∀ x ∈ s, OrderAt f x (k x)) ∧ (∑ x ∈ s, k x) = z
def Bounds : Prop := ∃ z, Total (G B) z ∧ z ≤ refined B ∧ refined B ≤ budget B ∧
  budget B ≤ 2*n - (wide B).card - 1 ∧ 2*n - (wide B).card - 1 ≤ 2*n - 2
end
end GL3

open GL3

theorem gl_H_zero {n : ℕ} (B : Book n) (h : Reduced B) : H B 0 = G B := by
  funext x
  have hv (i : Fin n) := (h.2.1 i).1
  simp [GL3.H, GL3.G, hv]

private lemma gl_p_mass {v : ℝ} (hv : 0 < v) : (∫ z : ℝ, GL3.p v z) = 1 := by
  have e (z : ℝ) : -(z^2) / (2*v) = -(1 / (2*v)) * z^2 := by ring
  simp only [GL3.p, e]
  rw [integral_div, integral_gaussian, show Real.pi / (1 / (2*v)) = 2*Real.pi*v by
    rw [div_div_eq_mul_div]; ring]
  exact div_self (by positivity)

theorem gl_convolution {h w : ℝ} (hh : 0 < h) (hw : 0 < w) (x μ : ℝ) : MeasureTheory.Integrable (fun y : ℝ => GL3.p h (x-y) * GL3.p w (y-μ)) ∧ (∫ y : ℝ, GL3.p h (x-y) * GL3.p w (y-μ)) = GL3.p (h+w) (x-μ) := by
  let v := h*w/(h+w)
  let m := (w*x+h*μ)/(h+w)
  have hv : 0 < v := by unfold v; positivity
  have hs : 0 < h+w := add_pos hh hw
  have prod (y : ℝ) : GL3.p h (x-y) * GL3.p w (y-μ) =
      GL3.p (h+w) (x-μ) * GL3.p v (y-m) := by
    unfold GL3.p
    rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    · unfold v m
      field_simp
      ring
    · unfold v
      field_simp
  simp_rw [prod]
  have mass : (∫ y : ℝ, GL3.p v (y-m)) = 1 := by
    rw [integral_sub_right_eq_self (GL3.p v) m, gl_p_mass hv]
  refine ⟨Integrable.const_mul ?_ _, ?_⟩
  · by_contra hn
    exact one_ne_zero (mass.symm.trans (integral_undef hn))
  · rw [integral_const_mul, mass, mul_one]

private def E (h x y : ℝ) := Real.exp (x*y/h-y^2/(2*h))
private theorem weight {h : ℝ} (hp : 0 < h) (x y : ℝ) : |y| * E h x y ≤ E h (x+h) y + E h (x-h) y := by
  have h1 : E h (x+h) y = E h x y * Real.exp y := by unfold E; rw [← Real.exp_add]; congr 1; field_simp; ring
  have h2 : E h (x-h) y = E h x y * Real.exp (-y) := by unfold E; rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [h1,h2,← mul_add,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact abs_le.mpr ⟨by linarith [Real.exp_pos y,Real.add_one_le_exp (-y)],by linarith [Real.exp_pos (-y),Real.add_one_le_exp y]⟩
private theorem dom {h : ℝ} (hp : 0 < h) (x z y : ℝ) (hz : z ∈ Set.Ioo (x-1) (x+1)) : E h z y ≤ E h (x+1) y + E h (x-1) y := by
  unfold E
  rcases le_total 0 y with hy|hy
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz.2.le hy) hp.le) le_rfl)
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right hz.1.le hy) hp.le) le_rfl)
private theorem dE (h x y : ℝ) : HasDerivAt (fun z => E h z y) (E h x y * (y/h)) x := by
  simpa [E] using ((((hasDerivAt_id' x).mul_const y).div_const h).sub_const (y^2/(2*h))).exp
private theorem tint {h : ℝ} (hp : 0 < h) {g : ℝ → ℝ} (hg : Continuous g) (hi : ∀ x, Integrable (fun y => E h x y * g y)) (x : ℝ) : Integrable (fun y => y * (E h x y * g y)) := by
  apply ((hi (x+h)).norm.add (hi (x-h)).norm).mono' (by unfold E; exact (by fun_prop : Continuous _).aestronglyMeasurable)
  apply Eventually.of_forall
  intro y
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,show ∀ z, |E h z y| = E h z y from fun z => abs_of_pos (Real.exp_pos _),← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight hp x y) (abs_nonneg _)
private theorem td {h : ℝ} (hp : 0 < h) {g : ℝ → ℝ} (hg : Continuous g) (hi : ∀ x, Integrable (fun y => E h x y * g y)) (x : ℝ) : HasDerivAt (fun z => ∫ y : ℝ, E h z y * g y) (∫ y : ℝ, E h x y * (y/h) * g y) x := by
  let D := fun z y => E h z y * (y/h) * g y
  have di (z : ℝ) : Integrable (D z) := by
    convert (tint hp hg hi z).div_const h using 1
    funext y
    unfold D
    ring
  have bd : ∀ᵐ y : ℝ, ∀ z ∈ Set.Ioo (x-1) (x+1), ‖D z y‖ ≤ ‖D (x+1) y‖ + ‖D (x-1) y‖ := by
    apply Eventually.of_forall
    intro y z hz
    simp only [D,Real.norm_eq_abs,abs_mul,show ∀ u, |E h u y| = E h u y from fun u => abs_of_pos (Real.exp_pos _),← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (dom hp x z y hz) (abs_nonneg _)) (abs_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z y => E h z y * g y) (F' := D) (Ioo_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1)) (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi x) (di x).aestronglyMeasurable bd ((di _).norm.add (di _).norm) (Eventually.of_forall fun y z _ => (dE h z y).mul_const (g y))).2
private theorem base {n : ℕ} (B : Book n) (t h : ℝ) (hp : 0 < h) : ContDiff ℝ ⊤ (tilt B t h []) ∧ ∀ x, Integrable (fun y => E h x y * H B t y) := by
  let S := Finset.univ.filter fun i => t < B.v i
  have hn (x) : p h x ≠ 0 := by unfold p; positivity
  have ev (x : ℝ) : Integrable (fun y => E h x y * H B t y) ∧ (∫ y : ℝ, E h x y * H B t y) = (p h x)⁻¹ * ∑ i ∈ S, B.b i * p (h+(B.v i-t)) (x-B.μ i) := by
    let f (i : Fin n) (y : ℝ) := B.b i * (p h (x-y) * p (B.v i-t) (y-B.μ i))
    have hw (i) (hi : i ∈ S) : 0 < B.v i-t := sub_pos.mpr (Finset.mem_filter.mp hi).2
    have hf (i) (hi : i ∈ S) : Integrable (f i) := (gl_convolution hp (hw i hi) x (B.μ i)).1.const_mul _
    have he : (fun y => E h x y * H B t y) = fun y => (p h x)⁻¹ * ∑ i ∈ S, f i y := by
      funext y
      have eq : p h x * E h x y = p h (x-y) := by unfold p E; rw [div_mul_eq_mul_div,← Real.exp_add]; congr 2; field_simp; ring
      apply mul_left_cancel₀ (hn x)
      rw [mul_inv_cancel_left₀ (hn x),← mul_assoc,eq,H,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    refine ⟨(integrable_finsetSum S hf).const_mul _,?_⟩
    rw [integral_const_mul,integral_finsetSum S hf]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold f
    rw [integral_const_mul,(gl_convolution hp (hw i hi) x (B.μ i)).2]
  refine ⟨?_,fun x => (ev x).1⟩
  have eq : tilt B t h [] = fun x => (p h x)⁻¹ * (∑ i ∈ S, B.b i * p (h+(B.v i-t)) (x-B.μ i)) + ∑ i ∈ fiber B t, B.b i * E h x (B.μ i) := by
    funext x
    simp only [tilt,fac,List.map_nil,List.prod_nil,mul_one,← (ev x).2,E]
  rw [eq]
  apply ContDiff.add
  · apply ContDiff.mul ((show ContDiff ℝ ⊤ (p h) by unfold p; fun_prop).inv hn)
    unfold p
    fun_prop
  · unfold E
    fun_prop

theorem gl_tilt {n : ℕ} (B : Book n) (t h : ℝ) (hp : 0 < h) (rs : List ℝ) : ContDiff ℝ ⊤ (tilt B t h rs) ∧ (∀ x, Integrable (fun y : ℝ => Real.exp (x*y/h-y^2/(2*h)) * fac rs y * H B t y)) ∧ ∀ a x : ℝ, h * deriv (tilt B t h rs) x - a * tilt B t h rs x = tilt B t h (a::rs) x := by
  let g := fun l y => fac l y * H B t y
  have cg (l) : Continuous (g l) := by
    have cf : Continuous (fac l) := by
      induction l with
      | nil => exact continuous_const (y := (1:ℝ))
      | cons a l ih => exact (continuous_id.sub (continuous_const (y := a))).mul ih
    exact cf.mul (by unfold H p; fun_prop)
  have hi (l : List ℝ) (x : ℝ) : Integrable (fun y => E h x y * g l y) := by
    induction l generalizing x with
    | nil => simpa [g,fac] using (base B t h hp).2 x
    | cons a l ih =>
      convert (tint hp (cg l) ih x).sub ((ih x).const_mul a) using 1
      funext y
      simp [g,fac]
      ring
  have step (l : List ℝ) (a x : ℝ) : h * deriv (tilt B t h l) x - a * tilt B t h l x = tilt B t h (a::l) x := by
    have rep (r : List ℝ) : tilt B t h r = fun z => (∫ y : ℝ, E h z y * g r y) + ∑ i ∈ fiber B t, B.b i * E h z (B.μ i) * fac r (B.μ i) := by funext z; simp only [tilt,g,E,mul_assoc]
    have da := HasDerivAt.fun_sum (u := fiber B t) (A := fun i z => B.b i * E h z (B.μ i) * fac l (B.μ i)) (A' := fun i => B.b i * (E h x (B.μ i) * (B.μ i/h)) * fac l (B.μ i)) (fun i _ => ((dE h x (B.μ i)).const_mul _).mul_const _)
    rw [rep l,rep (a::l),((td hp (cg l) (hi l) x).fun_add da).deriv]
    simp only [mul_add,add_sub_add_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
    congr 1
    · have hd : Integrable (fun y => E h x y * (y/h) * g l y) := by
        convert (tint hp (cg l) (hi l) x).div_const h using 1
        funext y
        ring
      rw [← integral_const_mul,← integral_const_mul,← integral_sub (hd.const_mul h) ((hi l x).const_mul a)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp [g,fac]; field_simp <;> ring
    · exact Finset.sum_congr rfl fun i _ => by simp [fac]; field_simp <;> ring
  refine ⟨?_,fun x => by simpa only [g,E,mul_assoc] using hi rs x,step rs⟩
  induction rs with
  | nil => exact (base B t h hp).1
  | cons a l ih =>
    rw [← funext (step l a)]
    have hd : ContDiff ℝ ⊤ (deriv (tilt B t h l)) := contDiff_iff_contDiffAt.mpr fun _ => ih.contDiffAt.analyticAt.deriv.contDiffAt
    exact (contDiff_const.mul hd).sub (contDiff_const.mul ih)

theorem gl_rolle {f : ℝ → ℝ} {I : Set ℝ} {L : ℕ} (hf : ContDiff ℝ ⊤ f) (hc : Convex ℝ I) (hd : Cap (deriv f) I L) : Cap f I (L+1) := by
  classical
  intro s w hs
  rcases s.eq_empty_or_nonempty with rfl|hn
  · simp
  let m := s.max' hn
  have hm : m ∈ s := s.max'_mem hn
  have hz (x) (hx : x ∈ s) : f x = 0 := by simpa using (hs x hx).2.2 0 (hs x hx).2.1
  have gap : ∀ x ∈ s.erase m, ∃ y, y ∈ I ∧ deriv f y = 0 ∧ x < y ∧ ∀ z ∈ s, x < z → y < z := by
    intro x hx
    obtain ⟨hne,hxs⟩ := mem_erase.mp hx
    obtain ⟨b,hb,hmin⟩ := (s.filter (x < ·)).exists_min_image id ⟨m,mem_filter.mpr ⟨hm,lt_of_le_of_ne (s.le_max' _ hxs) hne⟩⟩
    obtain ⟨hbs,hxb⟩ := mem_filter.mp hb
    obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_zero hxb hf.continuous.continuousOn ((hz x hxs).trans (hz b hbs).symm)
    exact ⟨y,hc.ordConnected.out (hs x hxs).1 (hs b hbs).1 (Set.Ioo_subset_Icc_self hy),hy',hy.1,fun z hzs hxz => hy.2.trans_le (hmin z (mem_filter.mpr ⟨hzs,hxz⟩))⟩
  choose! g hg using gap
  let t := (s.erase m).image g
  have ht : t.card = s.card - 1 := by
    unfold t
    rw [card_image_iff.mpr,card_erase_of_mem hm]
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((lt_trans ((hg x hx).2.2.2 y (mem_erase.mp hy).2 h) (hg y hy).2.2.1).ne he).elim
    · exact h
    · exact ((lt_trans ((hg y hy).2.2.2 x (mem_erase.mp hx).2 h) (hg x hx).2.2.1).ne he.symm).elim
  have dis : Disjoint s t := by
    refine disjoint_left.mpr ?_
    intro y hy ht'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
    exact (lt_irrefl _) ((hg x hx).2.2.2 _ hy (hg x hx).2.2.1)
  let v (x : ℝ) := if x ∈ s then w x - 1 else 1
  have he : ∑ x ∈ s ∪ t, v x ≤ L := by
    rw [← sum_filter_ne_zero]
    apply hd
    intro x hx
    obtain ⟨hu,hv⟩ := mem_filter.mp hx
    rcases mem_union.mp hu with h|h
    · refine ⟨(hs x h).1,Nat.pos_of_ne_zero hv,?_⟩
      intro j hj
      simp only [v,if_pos h] at hj
      rw [← iteratedDeriv_succ']
      exact (hs x h).2.2 _ (by omega)
    · have hns : x ∉ s := fun h' => disjoint_left.mp dis h' h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      refine ⟨(hg a ha).1,Nat.pos_of_ne_zero hv,?_⟩
      intro j hj
      simp [v,hns] at hj
      simpa [hj] using (hg a ha).2.1
  rw [sum_union dis] at he
  have he1 : ∑ x ∈ t, v x = t.card := by
    calc
      _ = ∑ _x ∈ t, 1 := sum_congr rfl fun x hx => if_neg (fun h => disjoint_left.mp dis h hx)
      _ = _ := by simp
  have he2 : ∑ x ∈ s, w x = (∑ x ∈ s, v x) + s.card := by
    calc
      _ = ∑ x ∈ s, (v x + 1) := sum_congr rfl fun x hx => by simp [v,hx,Nat.sub_add_cancel (hs x hx).2.1]
      _ = _ := by simp [sum_add_distrib]
  omega

theorem gl_multiplier {f g : ℝ → ℝ} {L : ℕ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (h : GL3.Cap (fun x => g x * f x) Set.univ L) : GL3.Cap f Set.univ L := by
  intro s w hs
  apply h s w
  intro x hx
  obtain ⟨hi,hp,hz⟩ := hs x hx
  refine ⟨hi,hp,?_⟩
  intro j hj
  change iteratedDeriv j (g * f) x = 0
  rw [iteratedDeriv_mul (hg.contDiffAt.of_le le_top) (hf.contDiffAt.of_le le_top)]
  exact Finset.sum_eq_zero fun i _ => by rw [hz (j-i) (by omega), mul_zero]

theorem gl_conjugate {f : ℝ → ℝ} {h a : ℝ} {L : ℕ} (hp : 0 < h) (hf : ContDiff ℝ ⊤ f) (hd : Cap (fun x => h * deriv f x - a * f x) Set.univ L) : Cap f Set.univ (L+1) := by
  let g := fun x : ℝ => Real.exp ((-a/h)*x)
  have hg : ContDiff ℝ ⊤ g := by unfold g; fun_prop
  have hc := hg.mul hf
  apply gl_multiplier hf hg
  apply gl_rolle hc convex_univ
  have hs : ContDiff ℝ ⊤ (deriv (g * f)) := contDiff_iff_contDiffAt.mpr fun _ => hc.contDiffAt.analyticAt.deriv.contDiffAt
  let u := fun x => h / g x
  have hu : ContDiff ℝ ⊤ u := contDiff_const.div hg (fun x => (Real.exp_pos _).ne')
  apply gl_multiplier hs hu
  have he : (fun x => u x * deriv (g * f) x) = fun x => h * deriv f x - a * f x := by
    funext x
    have h1 : HasDerivAt g (g x * (-a/h)) x := by simpa [g] using ((hasDerivAt_id' x).const_mul (-a/h)).exp
    rw [(h1.mul (hf.contDiffAt.analyticAt.differentiableAt.hasDerivAt)).deriv]
    have hx : g x ≠ 0 := (Real.exp_pos _).ne'
    unfold u
    field_simp
    ring
  rwa [he]

theorem gl_extract {f : ℝ → ℝ} {L : ℕ} (h : Cap f Set.univ L) : ∃ z, Total f z ∧ z ≤ L := by
  classical
  have fin : {x | f x = 0}.Finite := by
    by_contra hi
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hi (L+1)
    have hn := h s (fun _ => 1) (by
      intro x hx
      refine ⟨trivial,by decide,?_⟩
      intro j hj
      have h0 : j = 0 := by omega
      simpa [h0] using (show f x = 0 from hs hx))
    simp [hc] at hn
  have ex (x : ℝ) : ∃ j : ℕ, iteratedDeriv j f x ≠ 0 := by
    by_contra! he
    have hn := h {x} (fun _ => L+1) (by simpa using (show 0 < L+1 ∧ ∀ j < L+1, iteratedDeriv j f x = 0 from ⟨by omega,fun j _ => he j⟩))
    simp at hn
  let k := fun x => Nat.find (ex x)
  have hs (x : ℝ) : x ∈ fin.toFinset ↔ f x = 0 := fin.mem_toFinset
  have ho : ∀ x ∈ fin.toFinset, OrderAt f x (k x) := by
    intro x hx
    have hn : iteratedDeriv (k x) f x ≠ 0 := Nat.find_spec (ex x)
    refine ⟨Nat.pos_of_ne_zero (fun he => hn (by simpa [he] using (hs x).mp hx)), ?_, hn⟩
    exact fun j hj => not_not.mp (Nat.find_min (ex x) hj)
  exact ⟨_,⟨_,_,hs,ho,rfl⟩,h _ _ fun x hx => ⟨trivial,(ho x hx).1,(ho x hx).2.1⟩⟩
