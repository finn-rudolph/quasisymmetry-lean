module

public import QS.Proofs.PlaceMixtureAdvance
import Mathlib.Tactic.Ring

/-! Advance the actual three errors to the second integer power.
The projected first coefficient is unique once the error is O(z). -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w z f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t a b d : ℂ}

theorem Proj.read_limit (l : AtZero v z) (hp : Proj h v z x ⟨a,0,0,d⟩)
    (hx : HasLimit v ((x-algebraMap ℂ F a)/z) b) : b = d := by
  apply sub_eq_zero.mp
  apply l.unique (h := h)
  have hh := hp.2.add ((Quiet.small ((err l.nz).mp hx)).scale l.place (-1))
  convert hh using 1
  simp only [map_sub,map_neg,map_one]
  ring

namespace Spin

variable {B : Case}

def initialVal (y : F) (a b : ℂ) := algebraMap ℂ F a + algebraMap ℂ F b*y

theorem readVal (nf : f ≠ 0) :
    HasLimit v ((x - initialVal u a b) / f) d ↔ Rep v u 0 f x ⟨a,b,0,d⟩ := by
  rw [err nf,sub_sub]
  simp [Rep,vec,initialVal]

structure Two (v : Valuation F ℤᵐ⁰) (k x p Y : F) (j t n r X P U : ℂ) : Prop where
  tilt : ∃ a, Rep v k⁻¹ 0 (k⁻¹^2) x ⟨j*n,j*t*X,0,a⟩
  speed : ∃ b, Rep v k⁻¹ 0 (k⁻¹^2) (p-x) ⟨j*n*r,j*t*(P-X),0,b⟩
  spin : ∃ c, Rep v k⁻¹ 0 (k⁻¹^2) (k⁻¹*Y) ⟨t,t^2/n*U,0,c⟩

theorem Common.second (l : Common h v x p Y e j t B) (tests : Cross.Tests)
    (hn : eval (jet h x p Y e) exactN = 0) :
    Two v k x p Y j t (e 2) B.speed B.x₁ (B.p₁ (t^2) e) (B.u₁ (t^2) e) := by
  have hc := l.initial
  let a := j*e 2
  let X := j*t*B.x₁
  let V := j*t*(B.p₁ (t^2) e-B.x₁)
  let Z := t^2/e 2*B.u₁ (t^2) e
  have advance (m : ℕ) (hm : m = 0 ∨ m = 1) (u : F) (hu : u = if m = 0 then 0 else k⁻¹)
      (hx : v (x - initialVal u a X) < v (k⁻¹^m))
      (hp : v (p-x - initialVal u (a*B.speed) V) < v (k⁻¹^m))
      (hy : v (k⁻¹*Y - initialVal u t Z) < v (k⁻¹^m)) :
      ∃ A P U, HasLimit v ((x - initialVal u a X)/k⁻¹^(m+1)) A ∧
        HasLimit v ((p-x - initialVal u (a*B.speed) V)/k⁻¹^(m+1)) P ∧
        HasLimit v ((k⁻¹*Y - initialVal u t Z)/k⁻¹^(m+1)) U := by
    obtain ⟨w,r,d,A,P,U,hs,ha,hb,hc,hd⟩ := LiftJet.choose h l.rows.place l.rows.nz
      l.rows.sz hx hp hy
    rcases hd with ⟨-,rfl,-⟩ | ⟨rfl,h₁,h₂,he⟩
    · exact ⟨A,P,U,ha,hb,hc⟩
    exact (l.advance tests hn hm hu hs h₁ h₂ ((readVal hs.nf).mp ha)
      ((readVal hs.nf).mp hb) ((readVal hs.nf).mp hc) he).elim
  obtain ⟨A,P,U,ha,hp,hu⟩ := advance 0 (.inl rfl) 0 rfl
    (by simpa [HasLimit,initialVal,a] using l.tilt) (by simpa [HasLimit,initialVal,a] using l.speed)
    (by simpa [HasLimit,initialVal] using l.spin)
  simp only [initialVal,mul_zero,add_zero,Nat.zero_add,pow_one] at ha hp hu
  rw [Proj.read_limit l.zero hc.tilt ha] at ha
  rw [Proj.read_limit l.zero hc.speed hp] at hp
  rw [Proj.read_limit l.zero hc.spin hu] at hu
  obtain ⟨A',P',U',ha',hp',hu'⟩ := advance 1 (.inr rfl) k⁻¹ (by simp)
    (by simpa only [pow_one,initialVal,sub_sub] using (err l.rows.nz).mp ha)
    (by simpa only [pow_one,initialVal,sub_sub,add_assoc] using (err l.rows.nz).mp hp)
    (by simpa only [pow_one,initialVal,sub_sub] using (err l.rows.nz).mp hu)
  have hf := pow_ne_zero 2 l.rows.nz
  exact ⟨⟨A',(readVal hf).mp ha'⟩,⟨P',(readVal hf).mp hp'⟩,⟨U',(readVal hf).mp hu'⟩⟩

end Spin
end
end QS.PressurePlace.LiftJet
