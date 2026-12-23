module

public import QS.Proofs.ZeroJoinHighTrack
import QS.Proofs.ZeroJoinHighRemovable
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A tangential fraction cannot have strictly positive dot derivative. A fraction
with zero derivative is a real constant. The same argument treats both
cases, extending through all inflections before using the return time. -/

@[expose] public section

namespace QS.Meridian.High.Point.View

variable {A₀ : ℝ}

open Set
open scoped ContDiff
noncomputable section

variable {b : Point A₀} {K : Type} [Field K] {v : b.View K}
    {x y : K} {n d : E3 → ℝ}

def Ratio (v : b.View K) (x : K) := ∃ s, s ≠ 0 ∧ v.Analytic s ∧ v.Analytic (x*s)

theorem track_ratio {a : E3 → ℝ} (hn : v.Track (x*y) n) (hd : v.Track y d)
    (ha : v.Track (v.dot x) a) (p : b.join.Path) (h₀ : d (p.γ 0) ≠ 0) :
    ∃ g : ℝ → ℝ, (∀ t, HasDerivAt g (b.f.b (p.γ t)*(b.f.Iprime (p.γ t)*a (p.γ t))) t) ∧
      ∀ t, d (p.γ t) ≠ 0 → g t = n (p.γ t) / d (p.γ t) := by
  have hg := v.speed.mul (v.Itrack.mul ha)
  refine removable (n := n ∘ p.γ) (d := d ∘ p.γ)
    (a := (b.f.b*(b.f.Iprime*a)) ∘ p.γ)
    (hn.trace.an p) (hd.trace.an p) (hg.trace.an p) h₀ ?_
  intro t ht
  have h := (((hn.T.mul hd).sub (hn.mul hd.T))).equal
    (((v.Itrack.mul ha).mul hd).mul hd) (by rw [v.prod,v.scale]; ring) (p.stays t)
  simp only [Pi.mul_apply,Pi.sub_apply] at h
  rw [((p.scalar hn.trace.toInv t).div (p.scalar hd.trace.toInv t) ht).deriv]
  simp only [Pi.mul_apply,Function.comp_apply]
  apply (div_eq_iff (pow_ne_zero 2 (show d (p.γ t) ≠ 0 from ht))).mpr
  linear_combination b.f.b (p.γ t)*h

theorem Analytic.ratio (h : v.Analytic x) : v.Ratio x :=
  ⟨1,one_ne_zero,.one,by rwa [mul_one]⟩

namespace Ratio

theorem frac (hx : v.Analytic x) (hy : v.Analytic y) (hn : y ≠ 0) : v.Ratio (x/y) :=
  ⟨y,hn,hy,by rwa [div_mul_cancel₀ _ hn]⟩

theorem mul (hx : v.Ratio x) (hy : v.Ratio y) : v.Ratio (x*y) := by
  obtain ⟨s,hs,hsA,h⟩ := hx
  obtain ⟨t,ht,at',k⟩ := hy
  exact ⟨s*t,mul_ne_zero hs ht,hsA.mul at',by rw [mul_mul_mul_comm]; exact h.mul k⟩

theorem add (hx : v.Ratio x) (hy : v.Ratio y) : v.Ratio (x+y) := by
  obtain ⟨s,hs,hsA,h⟩ := hx
  obtain ⟨t,ht,at',k⟩ := hy
  refine ⟨s*t,mul_ne_zero hs ht,hsA.mul at',?_⟩
  rw [show (x+y)*(s*t) = x*s*t + s*(y*t) by ring]
  exact (h.mul at').add (hsA.mul k)

theorem inv (hx : v.Ratio x) (hn : x ≠ 0) : v.Ratio x⁻¹ := by
  obtain ⟨s,hs,hsA,h⟩ := hx
  exact ⟨x*s,mul_ne_zero hn hs,h,by rwa [inv_mul_cancel_left₀ hn]⟩

theorem dot (hx : v.Ratio x) : v.Ratio (v.dot x) := by
  obtain ⟨s,hs,hsA,h⟩ := hx
  refine ⟨s*s,mul_ne_zero hs hs,hsA.mul hsA,?_⟩
  rw [show v.dot x*(s*s) = v.C*(v.T (x*s)*s-x*s*v.T s) by rw [dot_eq,v.prod]; ring]
  exact Analytic.mul ⟨_,v.clock⟩ ((h.T.mul hsA).sub (h.mul hsA.T))

/-- A ratio whose `dot` is tracked by a positive function does not exist. -/
theorem no_pos (hx : v.Ratio x) {a : E3 → ℝ} (ha : v.Track (v.dot x) a)
    (hpos : ∀ y ∈ b.join.S, 0 < a y) : False := by
  obtain ⟨s,hs,⟨d,hd⟩,n,hn⟩ := hx
  obtain ⟨z,hz,h₀⟩ := hd.exists_ne hs
  obtain ⟨p,t,w,ht,hstart,hend⟩ := Join.path hz hz
  obtain ⟨g,hg,hval⟩ := track_ratio hn hd ha p (by rwa [hstart])
  have hm : StrictMono g := strictMono_of_deriv_pos fun u => by
    rw [(hg u).deriv]
    have h₁ := p.pos u
    have h₂ := b.reg.rho_pos (p.onU u)
    exact mul_pos h₁ (mul_pos (one_div_pos.mpr (mul_pos h₁ (pow_pos h₂ _))) (hpos _ (p.stays u)))
  have en : n (p.γ t) = n z := by rw [hend]; exact hn.trace.eq _ (b.join.inside hz) _
  have ed : d (p.γ t) = d z := by rw [hend]; exact hd.trace.eq _ (b.join.inside hz) _
  exact ht (hm.injective (by rw [hval t (by rwa [ed]),hval 0 (by rwa [hstart]),ed,en,hstart]))

theorem constant (hx : v.Ratio x) (he : v.dot x = 0) : ∃ r, x = v.num r := by
  obtain ⟨s,hs,⟨d,hd⟩,n,hn⟩ := hx
  obtain ⟨z,hz,h₀⟩ := hd.exists_ne hs
  let c := n z / d z
  have ha : v.Track (v.dot x) (fun _ => 0) := by rw [he]; exact .zero
  refine ⟨c, mul_right_cancel₀ hs (sub_eq_zero.mp (mul_right_cancel₀ hs ?_))⟩
  rw [zero_mul]
  apply ((hn.sub ((Track.num c).mul hd)).mul hd).is_zero
  intro y hy
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.zero_apply]
  by_cases h₁ : d y = 0
  · rw [h₁,mul_zero]
  obtain ⟨p,t,w,_,hstart,hend⟩ := Join.path hz hy
  obtain ⟨g,hg,hval⟩ := track_ratio hn hd ha p (by rwa [hstart])
  have heq := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => by rw [(hg u).deriv,mul_zero,mul_zero]) t 0
  have en : n (p.γ t) = n y := by rw [hend]; exact hn.trace.eq _ (b.join.inside hy) _
  have ed : d (p.γ t) = d y := by rw [hend]; exact hd.trace.eq _ (b.join.inside hy) _
  rw [hval t (by rwa [ed]),hval 0 (by rwa [hstart]),ed,en,hstart] at heq
  rw [(div_eq_iff h₁).mp heq,show n z / d z = c from rfl,sub_self,zero_mul]

end Ratio
end
end QS.Meridian.High.Point.View
