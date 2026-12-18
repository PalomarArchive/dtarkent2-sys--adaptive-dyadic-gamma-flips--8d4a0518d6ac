module

public import Lemmas.V3A

@[expose] public section

noncomputable section
open SQ4
open scoped Classical
open MeasureTheory Filter Topology Finset

open GL3

theorem gl_transport {n : ℕ} (B : GL3.Book n) {t s : ℝ} (hn : GL3.Next B t s) : GL3.H B s = fun x => GL3.p (t-s) x * GL3.tilt B t (t-s) [] x := by
  funext x
  have hh : 0 < t-s := sub_pos.mpr hn.1
  have kernel (y : ℝ) : p (t-s) x * Real.exp (x*y/(t-s)-y^2/(2*(t-s))) =
      p (t-s) (x-y) := by
    unfold p
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    field_simp
    ring
  let S := Finset.univ.filter fun i => t < B.v i
  have split : (Finset.univ.filter fun i => s < B.v i) = S ∪ fiber B t := by
    ext i
    simp only [S, fiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      exact (hn.2.2 i hi).lt_or_eq.imp_right Eq.symm
    · rintro (hi | hi)
      · exact hn.1.trans hi
      · rw [hi]; exact hn.1
  have hd : Disjoint S (fiber B t) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact (Finset.mem_filter.mp hi).2.ne (Finset.mem_filter.mp hj).2.symm
  have hw (i : Fin n) (hi : i ∈ S) : 0 < B.v i - t :=
    sub_pos.mpr (Finset.mem_filter.mp hi).2
  simp only [tilt, fac, List.map_nil, List.prod_nil, mul_one]
  conv_lhs => unfold H
  rw [split, Finset.sum_union hd, mul_add]
  congr 1
  · let f (i : Fin n) (y : ℝ) := B.b i * (p (t-s) (x-y) * p (B.v i-t) (y-B.μ i))
    have hf (i) (hi : i ∈ S) : Integrable (f i) :=
      (gl_convolution hh (hw i hi) x (B.μ i)).1.const_mul (B.b i)
    have point (y : ℝ) : p (t-s) x * (Real.exp (x*y/(t-s)-y^2/(2*(t-s))) * H B t y) =
        ∑ i ∈ S, f i y := by
      rw [← mul_assoc, kernel, H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact mul_left_comm _ _ _
    rw [← integral_const_mul]
    simp_rw [point]
    rw [integral_finsetSum S hf]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold f
    rw [integral_const_mul, (gl_convolution hh (hw i hi) x (B.μ i)).2,
      show t-s+(B.v i-t) = B.v i-s by ring]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : B.v i = t := (Finset.mem_filter.mp hi).2
    rw [he, mul_left_comm (p (t-s) x), kernel]

private theorem jetSignAux {f : ℝ → ℝ} {x : ℝ} {k : ℕ} (hf : AnalyticAt ℝ f x) (hz : ∀ j < k, iteratedDeriv j f x = 0) (hn : iteratedDeriv k f x ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, y ≠ x → |y-x| < r → 0 < f y * ((y-x)^k * iteratedDeriv k f x) := by
  induction k generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul] at hn ⊢
    obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ((hf.continuousAt.tendsto.mul_const (f x)).eventually_const_lt (show 0 < f x * f x by simpa [sq] using sq_pos_of_ne_zero hn))
    exact ⟨r,hr,fun y _ hy => h (by rwa [Real.dist_eq])⟩
  | succ k ih =>
    have hx : f x = 0 := by simpa using hz 0 (Nat.succ_pos k)
    rw [iteratedDeriv_succ'] at hn ⊢
    obtain ⟨r,hr,h⟩ := ih hf.deriv (fun j hj => by rw [← iteratedDeriv_succ']; exact hz _ (Nat.succ_lt_succ hj)) hn
    obtain ⟨s,hs,ha⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
    refine ⟨min r s,lt_min hr hs,?_⟩
    intro y hy hyr
    obtain ⟨hy1,hy2⟩ := lt_min_iff.mp hyr
    have he : ∃ c, deriv f c = slope f x y ∧ |c-x| < r ∧ 0 < (y-x)*(c-x) := by
      rw [abs_lt] at hy1 hy2
      have hd : ∀ z : ℝ, -s < z-x → z-x < s → DifferentiableAt ℝ f z := by
        intro z h1 h2
        exact (ha (y := z) (by rw [Real.dist_eq,abs_lt]; exact ⟨h1,h2⟩)).differentiableAt
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have hd' : ∀ z ∈ Set.Icc y x, DifferentiableAt ℝ f z := by
          rintro z ⟨h1,h2⟩
          exact hd z (by linarith) (by linarith)
        obtain ⟨c,⟨hc1,hc2⟩,hc⟩ := exists_deriv_eq_slope' f hlt (fun z hz' => (hd' z hz').continuousAt.continuousWithinAt) (fun z hz' => (hd' z (Set.Ioo_subset_Icc_self hz')).differentiableWithinAt)
        exact ⟨c,hc.trans (slope_comm f y x),abs_lt.mpr ⟨by linarith,by linarith⟩,mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hc2)⟩
      · have hd' : ∀ z ∈ Set.Icc x y, DifferentiableAt ℝ f z := by
          rintro z ⟨h1,h2⟩
          exact hd z (by linarith) (by linarith)
        obtain ⟨c,⟨hc1,hc2⟩,hc⟩ := exists_deriv_eq_slope' f hgt (fun z hz' => (hd' z hz').continuousAt.continuousWithinAt) (fun z hz' => (hd' z (Set.Ioo_subset_Icc_self hz')).differentiableWithinAt)
        exact ⟨c,hc,abs_lt.mpr ⟨by linarith,by linarith⟩,mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hc1)⟩
    obtain ⟨c,hc,hcr,hp⟩ := he
    have hcx : c ≠ x := by intro eq; simp [eq] at hp
    rw [slope_def_field,hx,sub_zero] at hc
    have hyf := (eq_div_iff (sub_ne_zero.mpr hy)).mp hc
    have hpos := mul_pos (h c hcx hcr) (mul_pos (pow_pos hp k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)))
    rw [← hyf]
    apply pos_of_mul_pos_left _ (sq_nonneg ((c-x)^k))
    rw [mul_pow] at hpos
    convert hpos using 1 <;> ring

theorem gl_sign {f : ℝ → ℝ} {x : ℝ} {k : ℕ} (hf : ContDiffAt ℝ ⊤ f x) (ho : GL3.OrderAt f x k) : ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, y ≠ x → |y-x| < r → 0 < f y * ((y-x)^k * iteratedDeriv k f x) := by
  exact jetSignAux hf.analyticAt ho.2.1 ho.2.2

private theorem factors (s : Finset ℝ) (k : ℝ → ℕ) : ∃ l : List ℝ, l.length = ∑ x ∈ s, k x ∧ ∀ y, fac l y = ∏ x ∈ s, (y-x)^k x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [fac]⟩
  | @insert x s hx ih =>
    obtain ⟨l,hl,he⟩ := ih
    refine ⟨List.replicate (k x) x ++ l,by simp [hl,hx],?_⟩
    intro y
    rw [prod_insert hx,← he]
    simp [fac]

theorem gl_orient {f : ℝ → ℝ} {z : ℕ} (hf : ContDiff ℝ ⊤ f) (ht : Total f z) : ∃ (rs : List ℝ) (e : ℝ), rs.length = z ∧ (∀ y, f y = 0 → fac rs y = 0) ∧ ∀ y, f y ≠ 0 → 0 < e * fac rs y * f y := by
  classical
  obtain ⟨s,k,hs,hk,rfl⟩ := ht
  obtain ⟨l,hl,he⟩ := factors s k
  have hz (y) (hy : f y = 0) : fac l y = 0 := by
    rw [he]
    have hm := (hs y).mpr hy
    exact prod_eq_zero hm (by simp [zero_pow (hk y hm).1.ne'])
  let F (y : ℝ) := fac l y * f y
  have loc (x : ℝ) : ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ y in 𝓝 x, f y ≠ 0 → 0 < c * F y := by
    let P (y : ℝ) := ∏ a ∈ s.erase x, (y-a)^k a
    have pc : Continuous P := by unfold P; fun_prop
    have pn : P x ≠ 0 := prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (sub_ne_zero.mpr (mem_erase.mp ha).1.symm)
    have ev := (pc.continuousAt (x := x)).tendsto.mul_const (P x)
    have ep := ev.eventually_const_lt (show 0 < P x * P x by simpa [sq] using sq_pos_of_ne_zero pn)
    by_cases hx : x ∈ s
    · obtain ⟨r,hr,hr'⟩ := gl_sign hf.contDiffAt (hk x hx)
      refine ⟨P x * iteratedDeriv (k x) f x,mul_ne_zero pn (hk x hx).2.2,?_⟩
      filter_upwards [ep, Metric.ball_mem_nhds x hr] with y hy hb
      intro hfy
      have hne : y ≠ x := fun e => hfy (e.symm ▸ (hs x).mp hx)
      have hy' := hr' y hne (by simpa [Metric.mem_ball,Real.dist_eq] using hb)
      have eq : fac l y = (y-x)^k x * P y := (he y).trans (mul_prod_erase s (fun a => (y-a)^k a) hx).symm
      unfold F
      rw [eq]
      convert mul_pos hy hy' using 1 <;> ring
    · have hn := mt (hs x).mpr hx
      have ef := (hf.continuous.continuousAt (x := x)).tendsto.mul_const (f x)
      refine ⟨P x * f x,mul_ne_zero pn hn,?_⟩
      filter_upwards [ep,ef.eventually_const_lt (show 0 < f x * f x by simpa [sq] using sq_pos_of_ne_zero hn)] with y hy hy'
      intro _
      have eq : fac l y = P y := by simp [P,erase_eq_of_notMem hx,he]
      unfold F
      rw [eq]
      convert mul_pos hy hy' using 1 <;> ring
  let U (e : ℝ) := {x : ℝ | ∀ᶠ y in 𝓝 x, f y ≠ 0 → 0 < e * F y}
  have op (e) : IsOpen (U e) := isOpen_setOf_eventually_nhds
  have cov : Set.univ ⊆ U 1 ∪ U (-1) := by
    intro x _
    obtain ⟨c,hc,h⟩ := loc x
    rcases lt_or_gt_of_ne hc with hneg|hpos
    · right
      exact h.mono fun y hy hn => by simpa using neg_pos.mpr (neg_of_mul_pos_right (hy hn) hneg.le)
    · left
      exact h.mono fun y hy hn => by simpa using pos_of_mul_pos_right (hy hn) hpos.le
  have dis : Disjoint (U 1) (U (-1)) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    have e : ∀ᶠ y in 𝓝 x, f y = 0 := (show ∀ᶠ y in 𝓝 x, f y ≠ 0 → 0 < 1 * F y from ha).and hb |>.mono fun y h => by by_contra hn; linarith [h.1 hn,h.2 hn]
    have hx := (hs x).mpr e.self_of_nhds
    have ee : f =ᶠ[𝓝 x] (fun _ => 0) := e
    exact (hk x hx).2.2 (by rw [ee.iteratedDeriv_eq]; simp)
  obtain ⟨e,hu⟩ : ∃ e : ℝ, Set.univ ⊆ U e := (isPreconnected_univ.subset_or_subset (op 1) (op (-1)) dis cov).elim (fun h => ⟨1,h⟩) (fun h => ⟨-1,h⟩)
  refine ⟨l,e,hl,hz,?_⟩
  intro y hy
  have hp : ∀ᶠ a in 𝓝 y, f a ≠ 0 → 0 < e * F a := hu (Set.mem_univ y)
  rw [mul_assoc]
  exact hp.self_of_nhds hy

theorem gl_mixed {n : ℕ} (B : Book n) (t : ℝ) {z : ℕ} (ht : Total (H B t) z) : Cert B t (z + 2 * D B t) := by
  have hc : ContDiff ℝ ⊤ (H B t) := by unfold H p; fun_prop
  obtain ⟨l,e,hl,hz,ho⟩ := gl_orient hc ht
  let J := univ.filter fun i => B.v i = t ∧ B.b i * H B t (B.μ i) < 0
  let r := J.toList.map B.μ
  let q := l ++ (r ++ r)
  have eq (y : ℝ) : fac q y = fac l y * (fac r y)^2 := by simp [fac,q,sq]
  have pos (y) (hy : H B t y ≠ 0) (hr : fac r y ≠ 0) : 0 < e * fac q y * H B t y := by
    rw [eq]
    convert mul_pos (ho y hy) (sq_pos_of_ne_zero hr) using 1 <;> ring
  have nonneg (y) : 0 ≤ e * fac q y * H B t y := by
    by_cases hy : H B t y = 0
    · simp [hy]
    by_cases hr : fac r y = 0
    · simp [eq,hr]
    exact (pos y hy hr).le
  refine ⟨q,by simp [q,r,hl,D,J,two_mul],?_⟩
  intro h hp x
  let K := fun y : ℝ => Real.exp (x*y/h-y^2/(2*h))
  have hI : 0 < ∫ y : ℝ, e * (K y * fac q y * H B t y) := by
    obtain ⟨s,k,hs,_⟩ := ht
    obtain ⟨y,hy⟩ := (s ∪ r.toFinset).exists_notMem
    have hn : H B t y ≠ 0 := fun he => hy (mem_union_left _ ((hs y).mpr he))
    have hr : fac r y ≠ 0 := by
      intro he
      obtain ⟨a,ha,ha'⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp he)
      exact hy (mem_union_right _ (List.mem_toFinset.mpr ((sub_eq_zero.mp ha').symm ▸ ha)))
    have cf (rs : List ℝ) : Continuous (fac rs) := by
      induction rs with
      | nil => exact continuous_const (y := (1:ℝ))
      | cons a l ih => exact (continuous_id.sub (continuous_const (y := a))).mul ih
    have cp := cf q
    have ck : Continuous K := by unfold K; fun_prop
    have ct : Continuous (fun u => e * (K u * fac q u * H B t u)) := continuous_const.mul ((ck.mul cp).mul hc.continuous)
    refine integral_pos_of_integrable_nonneg_nonzero (x := y) ct (((gl_tilt B t h hp q).2.1 x).const_mul e) ?_ ?_
    · intro u
      change 0 ≤ e * (K u * fac q u * H B t u)
      convert mul_nonneg (show 0 ≤ K u from (Real.exp_pos _).le) (nonneg u) using 1 <;> ring
    · apply ne_of_gt
      change 0 < e * (K y * fac q y * H B t y)
      convert mul_pos (show 0 < K y from Real.exp_pos _) (pos y hn hr) using 1 <;> ring
  rw [integral_const_mul] at hI
  suffices 0 < e * tilt B t h q x from right_ne_zero_of_mul this.ne'
  unfold tilt
  rw [mul_add,Finset.mul_sum]
  refine add_pos_of_pos_of_nonneg hI (Finset.sum_nonneg ?_)
  intro i hi
  by_cases hy : H B t (B.μ i) = 0
  · simp [eq,hz _ hy]
  by_cases ha : B.b i * H B t (B.μ i) < 0
  · have hr : fac r (B.μ i) = 0 := List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨B.μ i,List.mem_map.mpr ⟨i,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,ha⟩),rfl⟩,sub_self _⟩)
    simp [eq,hr]
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hy)
  convert mul_nonneg (mul_nonneg (le_of_not_gt ha) (nonneg (B.μ i))) (Real.exp_pos (x*B.μ i/h-(B.μ i)^2/(2*h))).le using 1 <;> ring

set_option maxHeartbeats 1000000 in
theorem gl_pure {n : ℕ} (B : GL3.Book n) (hr : GL3.Reduced B) {t : ℝ} (ht : (GL3.fiber B t).Nonempty) (hm : ∀ i, B.v i ≤ t) : GL3.Cert B t (GL3.V B) := by
  classical
  have hw : fiber B t = wide B := by
    obtain ⟨a,ha⟩ := ht
    have ha' := (Finset.mem_filter.mp ha).2
    ext i
    simp only [fiber, wide, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e j => (hm j).trans_eq e.symm, fun h => le_antisymm (hm i) (ha' ▸ h a : t ≤ B.v i)⟩
  rw [hw] at ht
  have inj (i j : Fin n) (hi : i ∈ wide B) (hj : j ∈ wide B) (e : B.μ i = B.μ j) : i = j :=
    hr.2.2 (Prod.ext e (le_antisymm ((Finset.mem_filter.mp hj).2 i) ((Finset.mem_filter.mp hi).2 j)))
  let S := ((wide B ×ˢ wide B).filter fun ij =>
    B.μ ij.1 < B.μ ij.2 ∧ B.b ij.1 * B.b ij.2 < 0 ∧
    ¬ ∃ k ∈ wide B, B.μ ij.1 < B.μ k ∧ B.μ k < B.μ ij.2)
  let m := fun q : Fin n × Fin n => (B.μ q.1 + B.μ q.2) / 2
  let rs := S.toList.map m
  let f := fun i (q : Fin n × Fin n) => B.μ i - m q
  have facp (i : Fin n) : fac rs (B.μ i) = ∏ q ∈ S, f i q := by
    unfold fac rs
    rw [List.map_map]
    exact congrArg (fun z : Multiset (Fin n × Fin n) => (z.map (f i)).prod) (Finset.coe_toList S)
  refine ⟨rs, by simp only [rs, List.length_map, Finset.length_toList]; rfl, ?_⟩
  let w := fun i => B.b i * fac rs (B.μ i)
  have side (i : Fin n) (hi : i ∈ wide B) (q : Fin n × Fin n) (hq : q ∈ S) :
      B.μ i ≤ B.μ q.1 ∨ B.μ q.2 ≤ B.μ i := by
    by_contra! h
    exact (Finset.mem_filter.mp hq).2.2.2 ⟨i,hi,h.1,h.2⟩
  have nz (i : Fin n) (hi : i ∈ wide B) : w i ≠ 0 := by
    unfold w
    rw [facp]
    refine mul_ne_zero (hr.2.1 i).2 (Finset.prod_ne_zero_iff.mpr ?_)
    intro q hq
    have h := (Finset.mem_filter.mp hq).2.1
    dsimp [f,m]
    rcases side i hi q hq with e|e <;> linarith
  have adj (i j : Fin n) (hi : i ∈ wide B) (hj : j ∈ wide B) (hij : B.μ i < B.μ j)
      (gap : ¬ ∃ k ∈ wide B, B.μ i < B.μ k ∧ B.μ k < B.μ j) : 0 < w i * w j := by
    let g := fun q => f i q * f j q
    have other (q : Fin n × Fin n) (hq : q ∈ S) (ne : q ≠ (i,j)) : 0 < g q := by
      obtain ⟨hp,hlt,_,_⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
      dsimp [g,f,m]
      rcases side i hi q hq with e|e
      · rcases side j hj q hq with d|d
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have ea := e.eq_or_lt.resolve_right (fun h => gap ⟨q.1,ha,h,hlt.trans_le d⟩)
          have eb := d.eq_or_lt.resolve_right (fun h => gap ⟨q.2,hb,e.trans_lt hlt,h⟩)
          exact (ne (Prod.ext (inj _ _ ha hi ea.symm) (inj _ _ hb hj eb))).elim
      · exact mul_pos (by linarith) (by linarith)
    have eq : w i * w j = B.b i * B.b j * ∏ q ∈ S, g q := by
      simp only [w, facp,g,Finset.prod_mul_distrib]
      ring
    rw [eq]
    rcases lt_or_gt_of_ne (mul_ne_zero (hr.2.1 i).2 (hr.2.1 j).2) with neg|pos
    · have hp : (i,j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hij,neg,gap⟩
      rw [← Finset.mul_prod_erase S g hp]
      have hn : g (i,j) < 0 := by
        dsimp [g,f,m]
        exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      exact mul_pos_of_neg_of_neg neg (mul_neg_of_neg_of_pos hn (Finset.prod_pos fun q h => other q (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1))
    · refine mul_pos pos (Finset.prod_pos fun q h => other q h ?_)
      rintro rfl
      exact (not_lt_of_ge pos.le) (Finset.mem_filter.mp h).2.2.1
  obtain ⟨a,ha,amin⟩ := Finset.exists_min_image _ B.μ ht
  have good (i : Fin n) (hi : i ∈ wide B) : 0 < w a * w i := by
    by_contra bad
    obtain ⟨j,hj,jmin⟩ := Finset.exists_min_image ((wide B).filter fun k => ¬ 0 < w a * w k) B.μ ⟨i,Finset.mem_filter.mpr ⟨hi,bad⟩⟩
    obtain ⟨hj,bj⟩ := Finset.mem_filter.mp hj
    have aj : B.μ a < B.μ j := (amin j hj).lt_of_ne fun e => by
      have E := inj a j ha hj e
      apply bj
      rw [← E, ← sq]
      exact sq_pos_of_ne_zero (nz a ha)
    obtain ⟨k,hk,kmax⟩ := Finset.exists_max_image ((wide B).filter fun k => B.μ k < B.μ j) B.μ ⟨a,Finset.mem_filter.mpr ⟨ha,aj⟩⟩
    obtain ⟨hk,kj⟩ := Finset.mem_filter.mp hk
    have ak : 0 < w a * w k := by
      by_contra b
      exact kj.not_ge (jmin k (Finset.mem_filter.mpr ⟨hk,b⟩))
    have p := adj k j hk hj kj (by
      rintro ⟨l,hl,kl,lj⟩
      exact kl.not_ge (kmax l (Finset.mem_filter.mpr ⟨hl,lj⟩)))
    apply bj
    apply pos_of_mul_pos_left _ (sq_nonneg (w k))
    convert mul_pos ak p using 1 <;> ring
  intro h _ x
  have hz (y : ℝ) : H B t y = 0 := by
    simp [H, show ∀ i, ¬ t < B.v i from fun i => not_lt.mpr (hm i)]
  simp only [tilt,hz,mul_zero,MeasureTheory.integral_zero,zero_add,hw]
  apply right_ne_zero_of_mul (a := w a)
  rw [Finset.mul_sum]
  apply ne_of_gt
  refine Finset.sum_pos (fun i hi => ?_) ht
  rw [mul_right_comm (B.b i), ← mul_assoc]
  exact mul_pos (good i hi) (Real.exp_pos _)
