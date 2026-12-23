module

public import QS.Lib.ParticularAlgPolarJets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {R : Type} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ Germ}
  {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  {q : Collapse A V (relative p) R}
variable {K U G J B S Y : R}

variable (o : Point k n x p T j q K U G J B Y)
  (r : Forced k n x p T i b pp d f H)

open Cert Symbols Rows

include o r

theorem read_raw (c : ℕ → ℂ) :
    ∃ z : ℕ → R, ∀ i, Marked q p (band i) (initial c k n x p T i) (z i) := by
  have h₁ : Marked q p 1 T (-J) := by rw [Marked,pow_one];exact o.polar
  have h₂ := step (o.w r) h₁
  have h₃ := step (o.w r) h₂
  have h₄ := step (o.w r) h₃
  have h₅ : Marked q p 1 p 1 := by rw [Marked,pow_one,mul_inv_cancel₀ o.pn];exact Image.one q
  have hx : Marked q p 1 x 0 := by rw [Marked,pow_one];exact o.u
  have h (l : ℕ) : ∃ a : R, Marked q p (band l) (initial c k n x p T l) a := by
    match l with
    | 0 => exact ⟨_,.plain o.curvature⟩
    | 1 => exact ⟨_,.plain o.inv⟩
    | 2 => exact ⟨_,.plain (show Image q n (q.proj ⟨n,o.n⟩) from ⟨o.n,rfl⟩)⟩
    | 3 => exact ⟨_,.plain (Image.scalar q (c 3))⟩
    | 4 => exact ⟨_,hx⟩
    | 5 => exact ⟨_,h₅⟩
    | 6 => exact ⟨_,o.w r⟩
    | 7 => exact ⟨_,(pJets o r).1⟩
    | 8 => exact ⟨_,(pJets o r).2⟩
    | 9 => exact ⟨_,.plain (Image.scalar q (c 9))⟩
    | 10 => exact ⟨_,.plain (Image.scalar q (c 10))⟩
    | 11 => exact ⟨_,.plain (Image.scalar q (c 11))⟩
    | 12 => exact ⟨_,h₁⟩
    | 13 => exact ⟨_,h₂⟩
    | 14 => exact ⟨_,h₃⟩
    | 15 => exact ⟨_,h₄⟩
    | 16 => exact ⟨_,(Marked.plain (Image.scalar q (c 16))).raise o.small (by decide)⟩
    | 17 => exact ⟨_,(Marked.plain (Image.scalar q (c 17))).raise o.small (by decide)⟩
    | 18 => exact ⟨_,(Marked.plain (Image.scalar q (c 18))).raise o.small (by decide)⟩
    | l+19 => exact ⟨_,.plain (Image.scalar q (c (l+19)))⟩
  exact Classical.axiomOfChoice h

theorem read_grouped (c : ℕ → ℂ) {z : ℕ → R}
    (hz : ∀ i, Marked q p (band i) (initial c k n x p T i) (z i)) :
    let S := rate q.δ B Y
    ∃ u : ℕ → R, (∀ i, Marked q p (band i) (grouped (initial c k n x p T) i) (u i)) ∧
      u 4 = 0 ∧ Face u K U G J B S Y (q.δ S) := by
  let u : ℕ → R
    | 9 => G
    | 16 => J*G*B
    | 17 => J*G*det2 B (rate q.δ B Y) Y
    | 18 => J*G*det3 B (rate q.δ B Y) Y (q.δ (rate q.δ B Y))
    | i => z i
  have hp : Marked q p 1 p 1 := by rw [Marked,pow_one,mul_inv_cancel₀ o.pn];exact Image.one q
  have hx : Marked q p 1 x 0 := by rw [Marked,pow_one];exact o.u
  have ht : Marked q p 1 T (-J) := by rw [Marked,pow_one];exact o.polar
  refine ⟨u,?_, Image.unique (hz 4) hx, Image.unique (hz 0) (Marked.plain o.curvature),
    Image.unique (hz 1) (Marked.plain o.inv), Image.unique (hz 5) hp, Image.unique (hz 6) (o.w r),
    Image.unique (hz 7) (pJets o r).1, Image.unique (hz 8) (pJets o r).2, rfl,
    Image.unique (hz 12) ht, rfl,rfl,rfl,o.radius r,o.cancel r,o.gUnit r,o.sq⟩
  intro l
  match l with
  | 0 => exact hz 0
  | 1 => exact hz 1
  | 2 => exact hz 2
  | 3 => exact hz 3
  | 4 => exact hz 4
  | 5 => exact hz 5
  | 6 => exact hz 6
  | 7 => exact hz 7
  | 8 => exact hz 8
  | 9 => exact .plain (by
    change Image q (p*p+T*T) G
    rw [← pow_two,← pow_two]
    exact o.norm)
  | 10 => exact hz 10
  | 11 => exact hz 11
  | 12 => exact hz 12
  | 13 => exact hz 13
  | 14 => exact hz 14
  | 15 => exact hz 15
  | 16 => exact o.spin r
  | 17 => exact (crossJets o r).1
  | 18 => exact (crossJets o r).2
  | l+19 => exact hz (l+19)

theorem cut {c : ℕ → ℂ}
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) : Nonempty (Sheet k p T j q) := by
  obtain ⟨z,hz⟩ := read_raw o r c
  obtain ⟨u,hu,hx,hf⟩ := read_grouped o r c hz
  have hc := band_zero BandC.lifted_ok BandC.mul_ok BandC.regrouped_ok
    BandC.lower_fits BandC.regrouped_fits BandC.face_check o.small hx hz hu hC
  have hm := band_zero BandM.lifted_ok BandM.mul_ok BandM.regrouped_ok
    BandM.lower_fits BandM.regrouped_fits BandM.face_check o.small hx hz hu hM
  obtain ⟨h₁,h₂⟩ := hf.equations hc hm
  refine ⟨⟨Y,B,rate q.δ B Y,o.y,o.beta,o.yUnit r,o.yD r,?_,h₁,h₂⟩⟩
  change q.δ B = _
  unfold rate
  ring

end

end QS.ParticularAlg.Signed
