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

def keys (B : List Term) : List (ℚ × ℚ) := (B.map (fun t => (t.μ, t.v))).dedup

def massAt (B : List Term) (p : ℚ × ℚ) : ℚ :=
  ((B.filter (fun t => (t.μ, t.v) = p)).map (fun t => t.a)).sum

def v3book (B : List Term) : GL3.Book (keys B).length where
  μ := fun i => ((keys B).get i).1
  v := fun i => ((keys B).get i).2
  b := fun i => (massAt B ((keys B).get i) : ℝ) *
    Real.sqrt (2*Real.pi*(((keys B).get i).2 : ℝ))

def rem42AB : GL3.Book 2 := ⟨![0, 0], ![9, 4], ![-2, 1]⟩
def rem42ABC : GL3.Book 3 := ⟨![0, 0, 0], ![9, 4, 3], ![-2, 1, 1]⟩

end SQ6
