module

public import Mathlib

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace SQ4
structure Term where
  a : ℚ
  μ : ℚ
  v : ℚ
structure Cell where
  l : ℚ
  r : ℚ
  flip : Bool
abbrev Box := ℚ × ℚ
def pt (x : ℚ) : Box := (x,x)
def mul (u w : Box) : Box :=
  let a := u.1*w.1
  let b := u.1*w.2
  let c := u.2*w.1
  let d := u.2*w.2
  (min (min a b) (min c d), max (max a b) (max c d))
def ker (t : Term) (l r : ℚ) : Box :=
  let d : Box := (l-t.μ,r-t.μ)
  let s := mul d d
  let p := max 0 s.1 / (2*t.v)
  let q := s.2 / (2*t.v)
  ((max 0 (1-q/64))^64, 1/(1+p/64)^64)
def box (B : List Term) (l r : ℚ) (slope : Bool) : Box :=
  (B.map fun t =>
    let u := mul (pt t.a) (ker t l r)
    if slope then mul u ((t.μ-r)/t.v,(t.μ-l)/t.v) else u).foldr
      (fun u w => (u.1+w.1,u.2+w.2)) (0,0)
def away (u : Box) : Bool := decide (0 < u.1 ∨ u.2 < 0)
def opp (u w : Box) : Bool := decide ((u.2 < 0 ∧ 0 < w.1) ∨ (w.2 < 0 ∧ 0 < u.1))
def valid (B : List Term) : Bool := B.all fun t => decide (0 < t.v)
def test (B : List Term) (c : Cell) : Bool :=
  if c.flip then opp (box B c.l c.l false) (box B c.r c.r false) && away (box B c.l c.r true)
  else away (box B c.l c.r false)
def chain (R : ℚ) : ℚ → List Cell → Bool
  | x, [] => decide (x = R)
  | x, c :: cs => decide (x = c.l ∧ c.l < c.r) && chain R c.r cs
def check (B : List Term) (L R : ℚ) (cs : List Cell) : Bool :=
  valid B && decide (L < R) && chain R L cs && cs.all (test B)
def hits (cs : List Cell) := cs.filter (fun c => c.flip)
def mid (c : Cell) := (c.l+c.r)/2
def rad (c : Cell) := (c.r-c.l)/2
def run (B : List Term) (L R : ℚ) (cs : List Cell) : Option (List Cell) :=
  if check B L R cs then some (hits cs) else none
def F (B : List Term) (x : ℝ) : ℝ :=
  (B.map fun t => (t.a : ℝ) * Real.exp (-((x-(t.μ : ℝ))^2)/(2*(t.v : ℝ)))).sum
def Inside (u : Box) (x : ℝ) : Prop := (u.1 : ℝ) ≤ x ∧ x ≤ (u.2 : ℝ)
def Closed (c : Cell) := Set.Icc (c.l : ℝ) (c.r : ℝ)
def Correct (f : ℝ → ℝ) (c : Cell) : Prop :=
  if c.flip then
    f c.l * f c.r < 0 ∧ (∀ y ∈ Closed c, deriv f y ≠ 0) ∧
    ∃ z ∈ Set.Ioo (c.l : ℝ) (c.r : ℝ), f z = 0 ∧ deriv f z ≠ 0 ∧
      |z - (mid c : ℝ)| ≤ (rad c : ℝ) ∧ ∀ y ∈ Closed c, f y = 0 → y = z
  else ∀ y ∈ Closed c, f y ≠ 0
def Complete (f : ℝ → ℝ) (L R : ℚ) (cs out : List Cell) : Prop :=
  L < R ∧ out = hits cs ∧ (∀ c ∈ cs, c.l < c.r ∧ Closed c ⊆ Set.Icc (L : ℝ) (R : ℝ) ∧ Correct f c) ∧
  (∀ x ∈ Set.Icc (L : ℝ) (R : ℝ), ∃ c ∈ cs, x ∈ Closed c) ∧
  cs.Pairwise (fun a b => a.r ≤ b.l) ∧ f L ≠ 0 ∧ f R ≠ 0
end SQ4

namespace GL3
structure Book (n : ℕ) where
  μ : Fin n → ℝ
  v : Fin n → ℝ
  b : Fin n → ℝ
variable {n : ℕ} (B : Book n)
def Reduced : Prop := 0 < n ∧ (∀ i, 0 < B.v i ∧ B.b i ≠ 0) ∧
  Function.Injective (fun i => (B.μ i, B.v i))
def p (v y : ℝ) := Real.exp (-(y^2) / (2*v)) / Real.sqrt (2*Real.pi*v)
def G (x : ℝ) := ∑ i, B.b i * p (B.v i) (x - B.μ i)
def wide := Finset.univ.filter fun i => ∀ j, B.v j ≤ B.v i
def V := ((wide B ×ˢ wide B).filter fun ij =>
  B.μ ij.1 < B.μ ij.2 ∧ B.b ij.1 * B.b ij.2 < 0 ∧
  ¬ ∃ k ∈ wide B, B.μ ij.1 < B.μ k ∧ B.μ k < B.μ ij.2).card
def lower := (Finset.univ.image B.v).filter fun t => ∃ i, t < B.v i
def H (t x : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => t < B.v i),
  B.b i * p (B.v i - t) (x - B.μ i)
def D (t : ℝ) := (Finset.univ.filter fun i =>
  B.v i = t ∧ B.b i * H B t (B.μ i) < 0).card
def refined := V B + 2 * ∑ t ∈ lower B, D B t
end GL3

namespace SQ6
open SQ4

def kerN (t : Term) (N : ℕ) (l r : ℚ) : Box :=
  let d : Box := (l-t.μ,r-t.μ)
  let s := mul d d
  let p := max 0 s.1 / (2*t.v)
  let q := s.2 / (2*t.v)
  ((max 0 (1-q/(N:ℚ)))^N, 1/(1+p/(N:ℚ))^N)

def boxN (B : List Term) (N : ℕ) (l r : ℚ) (slope : Bool) : Box :=
  (B.map fun t =>
    let u := mul (pt t.a) (kerN t N l r)
    if slope then mul u ((t.μ-r)/t.v,(t.μ-l)/t.v) else u).foldr
      (fun u w => (u.1+w.1,u.2+w.2)) (0,0)

def qCell (t : Term) (l r : ℚ) : ℚ := (mul (l-t.μ,r-t.μ) (l-t.μ,r-t.μ)).2 / (2*t.v)

structure VCell where
  l : ℚ
  r : ℚ
  N : ℕ
  flip : Bool

def VCell.toCell (c : VCell) : Cell := ⟨c.l, c.r, c.flip⟩

def vtest (B : List Term) (c : VCell) : Bool :=
  decide (0 < c.N) &&
    (if c.flip then
      opp (boxN B c.N c.l c.l false) (boxN B c.N c.r c.r false) &&
        away (boxN B c.N c.l c.r true)
    else away (boxN B c.N c.l c.r false))

def vchain (R : ℚ) : ℚ → List VCell → Bool
  | x, [] => decide (x = R)
  | x, c :: cs => decide (x = c.l ∧ c.l < c.r) && vchain R c.r cs

def vcheck (B : List Term) (L R : ℚ) (cs : List VCell) : Bool :=
  valid B && decide (L < R) && vchain R L cs && cs.all (vtest B)

def vhits (cs : List VCell) : List VCell := cs.filter (fun c => c.flip)

def vrun (B : List Term) (L R : ℚ) (cs : List VCell) : Option (List VCell) :=
  if vcheck B L R cs then some (vhits cs) else none

theorem encloseN (B : List Term) (N : ℕ) (hN : 0 < N) (l r : ℚ) (x : ℝ)
    (hv : valid B = true) (hx : x ∈ Set.Icc (l : ℝ) (r : ℝ)) :
    Inside (boxN B N l r false) (F B x) ∧ Inside (boxN B N l r true) (deriv (F B) x) := by sorry

theorem tail_positive (t : Term) (N : ℕ) (hN : 0 < N) (l r : ℚ)
    (hv : 0 < t.v) (ha : 0 < t.a) (hq : qCell t l r < (N : ℚ)) :
    0 < (boxN [t] N l r false).1 := by sorry

theorem tailtest_79 : away (boxN [⟨1, 0, 1⟩] 79 12 (25/2) false) = true := by sorry

theorem tailtest_64_fails : away (boxN [⟨1, 0, 1⟩] 64 12 (25/2) false) = false := by sorry

theorem vrun_sound (B : List Term) (L R : ℚ) (cs out : List VCell)
    (h : vrun B L R cs = some out) :
    valid B = true ∧ (∀ c ∈ cs, 0 < c.N) ∧
      Complete (F B) L R (cs.map VCell.toCell) (out.map VCell.toCell) := by sorry

theorem partial_ledger (B : List Term) (L R : ℚ) (cs out sub : List VCell)
    (h : vrun B L R cs = some out) (hsub : ∀ c ∈ sub, c ∈ cs) :
    ∀ x, (∃ c, c ∈ sub ∧ x ∈ Closed c.toCell) →
      (F B x = 0 ↔ ∃ c, c ∈ sub ∧ c.flip = true ∧ x ∈ Closed c.toCell ∧
        ∀ y ∈ Closed c.toCell, F B y = 0 → y = x) := by sorry

theorem material (B : List Term) (c : VCell) (eps : ℚ) (hv : valid B = true) (hN : 0 < c.N)
    (hlr : c.l < c.r) (hlo : -eps < (boxN B c.N c.l c.r false).1)
    (hhi : (boxN B c.N c.l c.r false).2 < eps) :
    ∀ x ∈ Closed c.toCell, |F B x| < (eps : ℝ) := by sorry

structure Contract where
  K : ℝ
  T : ℝ
  σ : ℝ
  r : ℝ
  q : ℝ
  oi : ℝ
  sign : ℝ
  hT : 0 < T
  hσ : 0 < σ

def stdPdf (u : ℝ) : ℝ := (1 / Real.sqrt (2*Real.pi)) * Real.exp (-(u^2)/2)
def d1Log (x K T σ r q : ℝ) : ℝ := (x - Real.log K + (r - q + σ^2/2)*T)/(σ*Real.sqrt T)

def Contract.gamma (c : Contract) (x : ℝ) : ℝ :=
  Real.exp (-(c.q*c.T)) * stdPdf (d1Log x c.K c.T c.σ c.r c.q) /
    (Real.exp x * c.σ * Real.sqrt c.T)

def Contract.gex (c : Contract) (x : ℝ) : ℝ :=
  (Real.exp x)^2 * c.gamma x * c.oi * c.sign

def Contract.term (c : Contract) (x : ℝ) : ℝ :=
  c.oi * c.sign * (Real.exp (-(c.q*c.T)) / (c.σ * Real.sqrt c.T * Real.sqrt (2*Real.pi))) *
    Real.exp (-((x - (Real.log c.K - (c.r - c.q + c.σ^2/2)*c.T))^2) / (2*(c.σ^2*c.T)))

theorem gex_bridge (c : Contract) (hK : 0 < c.K) (x : ℝ) :
    c.gex x = Real.exp x * c.term x := by sorry

theorem gex_zero_iff (c : Contract) (hK : 0 < c.K) (x : ℝ) :
    c.gex x = 0 ↔ c.term x = 0 := by sorry

theorem cluster (B : List Term) (c : Cell) (κ : ℚ) (hlr : c.l < c.r) (hκ : 0 < κ)
    (hdd : ∀ x ∈ Closed c, (κ:ℝ) ≤ |iteratedDeriv 2 (F B) x|) :
    (∀ S : Finset ℝ, (∀ z ∈ S, z ∈ Closed c ∧ F B z = 0) → S.card ≤ 2) ∧
    (F B (c.l : ℝ) * F B (c.r : ℝ) < 0 →
      ∃ z ∈ Set.Ioo (c.l : ℝ) (c.r : ℝ), F B z = 0 ∧ deriv (F B) z ≠ 0 ∧
        ∀ y ∈ Closed c, F B y = 0 → y = z) := by sorry

theorem centered (B : List Term) (c : Cell) (M2 : ℝ) (hlr : c.l < c.r)
    (hM2 : ∀ x ∈ Closed c, |iteratedDeriv 2 (F B) x| ≤ M2) :
    ∀ x ∈ Closed c,
      |F B x - (F B (mid c) + deriv (F B) (mid c) * (x - mid c))| ≤ M2/2 * (x - mid c)^2 := by sorry

theorem shrink (B : List Term) (c : Cell) (M2 : ℝ) (hlr : c.l < c.r)
    (hM2 : ∀ x ∈ Closed c, |iteratedDeriv 2 (F B) x| ≤ M2) :
    ∀ x ∈ Closed c,
      |F B x - (F B (mid c) + deriv (F B) (mid c) * (x - mid c))| ≤ M2/2 * (rad c)^2 := by sorry

theorem dyadic_cert_exists (B : List Term) (L R : ℚ)
    (hv : valid B = true) (hLR : L < R)
    (hL : F B (L : ℝ) ≠ 0) (hR : F B (R : ℝ) ≠ 0)
    (hsimple : ∀ z ∈ Set.Icc (L : ℝ) (R : ℝ), F B z = 0 → deriv (F B) z ≠ 0) :
    ∃ (k0 J : ℕ), 1 ≤ J ∧ ∀ k ≥ k0,
      ∃ (cs out : List VCell), vrun B L R cs = some out ∧
        ∀ c ∈ cs, c.N = 2^k ∧
          ∃ i j : ℕ, i < j ∧ j ≤ i + J ∧ j ≤ 2^k ∧
            c.l = L + (i : ℚ) * (R - L) / ((2^k : ℕ) : ℚ) ∧
            c.r = L + (j : ℚ) * (R - L) / ((2^k : ℕ) : ℚ) := by sorry

theorem robust_term (alo ahi : ℚ) (t : Term) (ha : alo ≤ t.a ∧ t.a ≤ ahi)
    (N : ℕ) (hN : 0 < N) (l r : ℚ) (x : ℝ) (hx : x ∈ Set.Icc (l:ℝ) (r:ℝ)) (hv : 0 < t.v) :
    Inside (mul (alo, ahi) (kerN t N l r))
      (t.a * Real.exp (-((x-(t.μ:ℝ))^2)/(2*(t.v:ℝ)))) := by sorry

theorem variance_max (s vlo vhi : ℝ) (hs : 0 ≤ s) (hv : 0 < vlo) (hle : vlo ≤ vhi) :
    ∀ v ∈ Set.Icc vlo vhi,
      Real.exp (-s/(2*v)) / Real.sqrt (2*Real.pi*v) ≤
      Real.exp (-s/(2*(min (max s vlo) vhi))) /
        Real.sqrt (2*Real.pi*(min (max s vlo) vhi)) := by sorry

def keys (B : List Term) : List (ℚ × ℚ) := (B.map (fun t => (t.μ, t.v))).dedup

def massAt (B : List Term) (p : ℚ × ℚ) : ℚ :=
  ((B.filter (fun t => (t.μ, t.v) = p)).map (fun t => t.a)).sum

def v3book (B : List Term) : GL3.Book (keys B).length where
  μ := fun i => ((keys B).get i).1
  v := fun i => ((keys B).get i).2
  b := fun i => (massAt B ((keys B).get i) : ℝ) *
    Real.sqrt (2*Real.pi*(((keys B).get i).2 : ℝ))

theorem v3book_eq (B : List Term) (hv : valid B = true) (x : ℝ) :
    GL3.G (v3book B) x = F B x := by sorry

theorem v3book_reduced (B : List Term) (hv : valid B = true) (hne : B ≠ [])
    (hmass : ∀ p, p ∈ keys B → massAt B p ≠ 0) : GL3.Reduced (v3book B) := by sorry

theorem global_complete (B : List Term) (L R : ℚ) (cs out : List VCell) (C : ℕ)
    (hv : valid B = true) (hne : B ≠ [])
    (hmass : ∀ p, p ∈ keys B → massAt B p ≠ 0)
    (h : vrun B L R cs = some out) (hC : C = GL3.refined (v3book B))
    (hcount : out.length = C) :
    ∃ z : Fin C → ℝ, Function.Injective z ∧
      (∀ i, F B (z i) = 0 ∧ deriv (F B) (z i) ≠ 0) ∧
      ∀ x : ℝ, F B x = 0 ↔ ∃ i, z i = x := by sorry

def rem42AB : GL3.Book 2 := ⟨![0, 0], ![9, 4], ![-2, 1]⟩
def rem42ABC : GL3.Book 3 := ⟨![0, 0, 0], ![9, 4, 3], ![-2, 1, 1]⟩

theorem remark42_unused_allowance :
    GL3.Reduced rem42AB ∧ GL3.Reduced rem42ABC ∧
    (∀ x : ℝ, GL3.G rem42AB x < 0) ∧
    (0 < GL3.H rem42ABC 3 0) ∧
    GL3.D rem42ABC 3 = 0 ∧
    GL3.refined rem42AB = 2 ∧
    GL3.refined rem42ABC = 2 ∧
    ∃ x1 x2 : ℝ, x1 < 0 ∧ 0 < x2 ∧ GL3.G rem42ABC x1 = 0 ∧ GL3.G rem42ABC x2 = 0 := by sorry

end SQ6
