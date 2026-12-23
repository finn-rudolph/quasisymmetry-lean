module

public import QS.Proofs.AlgFastBranchException
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The moving x-axis (H1). In this chart the exceptional
solution satisfies b = a+2 and s+2b = 2a(1−a). -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} (u : Signed w)

def tiltP :=
  let a := u.a₀
  let x := u.x₀
  (-16*a^2+34*a*x-24*a-45*x^2+78*x-120)

def tiltQ :=
  let a := u.a₀
  let b := u.b₀
  let x := u.x₀
  2*(8*a^2*x-4*a^2+16*a*b*x-8*a*b+7*a*x^2+48*a*x-144*a-4*b^2+7*b*x^2+
    2*b*x-8*b+x^2-50*x+32)

def tiltT :=
  let a := u.a₀
  let b := u.b₀
  let x := u.x₀
  8*(-u.spin+2*a^2+5*a+b*x+5*b-3*x-16)

def tiltRow := u.tiltP*u.tiltA+u.tiltQ*u.tiltB+u.tiltT*u.tiltS

variable {u} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  {K : Type} [Field K] [Algebra ℂ K] {N : Germ}

namespace Path

variable (p : Path f χ N K)

structure TiltRows : Prop where
  radial : 2*p.φ (f.δ u.a₀) =
    p.φ (2*(u.b₀-3*u.a₀+2)*u.a₀+u.x₀*(u.a₀+1))
  spin : 2*p.φ (f.δ u.spin) = p.φ ((4*u.b₀-12*u.a₀-5*u.x₀)*u.spin+
    u.x₀*(5*u.x₀*(1-u.b₀)+13*u.a₀-12*u.a₀*u.b₀+u.b₀))
  pressure : p.φ (f.δ u.tiltRow) = p.φ (u.thirdRate-u.x₀)*p.φ u.tiltRow

theorem tilt_laws (g : u.Star χ) (h : p.TiltRows) (ht : p.φ u.t₀ = 1) :
    p.Law u.tiltA u.tiltB u.tiltS 4 ∧ p.Law u.tiltS u.tiltA u.tiltB 4 ∧
      p.Law u.tiltB u.tiltA u.tiltS 2 := by
  let a := u.a₀
  let x := u.x₀
  let b := u.b₀
  have hc : χ 2 ≠ 0 := by rw [map_ofNat]; norm_num
  have ha := h.radial
  have hs := h.spin
  have hx := p.dx
  simp only [rate₀,map_mul,map_add,sub_image,map_ofNat,map_one,ht] at ha hs hx
  refine ⟨⟨2,-4*a+3*x+8,2*(2*a*x+4*a+x),0,hc,?_,?_,?_⟩,
    ⟨2,-12*a+4*b-5*x,2*a-5*x,-12*a*x+4*a-5*x^2+x,hc,?_,?_,?_⟩,
    ⟨2,2*(b-a),-1,2,hc,?_,by intro h'; contradiction,?_⟩⟩
  · simp only [a,x,neg_image,map_add,map_mul,map_ofNat,g.a,g.x]; norm_num
  · intro _
    simp only [a,x,map_add,map_mul,map_ofNat,g.a,g.x,map_zero]; norm_num
  · simp only [a,x,tiltA,tiltB,map_add,f.δ.leibniz,smul_eq_mul,
      show f.δ 4 = 0 from f.δ.map_natCast 4,map_mul,map_zero,sub_image,neg_image,map_ofNat,hx]
    linear_combination (4+p.φ u.x₀)*ha
  · simp only [a,b,x,sub_image,neg_image,map_add,map_mul,map_ofNat,g.a,g.b,g.x]; norm_num
  · intro _
    simp only [a,x,sub_image,neg_image,map_add,map_mul,map_pow,map_ofNat,g.a,g.x]; norm_num
  · simp only [a,b,x,tiltS,tiltA,tiltB,sub_diff,f.δ.leibniz,smul_eq_mul,
      show f.δ 2 = 0 from f.δ.map_natCast 2,f.δ.map_one_eq_zero,map_add,sub_image,neg_image,
      map_pow,map_mul,map_ofNat,map_one,map_zero]
    linear_combination hs + (4*p.φ u.a₀-2)*ha
  · simp only [a,b,sub_image,map_mul,map_ofNat,g.a,g.b]; norm_num
  simp only [a,b,tiltB,tiltA,tiltS,sub_diff,map_add,show f.δ 2 = 0 from f.δ.map_natCast 2,
    f.db,rate₀,spin,map_mul,sub_image,neg_image,map_ofNat,map_one,map_zero,ht]
  linear_combination -ha

theorem tilt_two (g : u.Star χ) (hs : p.slots.b = 0) (e : p.Low 2 u.tiltA)
    (hz : p.coeff 2 u.tiltS = 0) : p.coeff 2 u.tiltB = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ha := e 1 (by decide)
  have h₁ : p.coeff 1 u.x₀ = 0 := by
    apply p.first_zero p.dx _ (by decide : 1 < 2)
    simp only [rate₀,sub_image,map_mul,g.x,g.t,g.b,g.a]
    norm_num
  have hl : p.Low 2 u.a₀ := by
    intro m hm
    interval_cases m
    · rw [p.value,g.a,map_zero]
    rw [tiltA,p.addAt,p.mulAt,g.a,map_zero,mul_zero,zero_add,h₁,add_zero,
      map_add,g.x,map_ofNat,add_zero,map_ofNat] at ha
    exact (mul_eq_zero.mp ha).resolve_right (by norm_num)
  have he : u.tiltS = u.s₀+2*u.b₀-(2*(1-u.a₀))*u.a₀ := by unfold tiltS spin; ring
  rw [he,p.subAt,p.addAt,p.prod_at _ hl,map_mul,sub_image,map_one,map_ofNat,g.a,
    map_mul,map_sub,map_one,map_ofNat,map_zero,show p.coeff 2 u.s₀ = 0 from hs,
    show p.coeff 2 (2*u.b₀) = 2*p.coeff 2 u.b₀ from p.scaleAt 2 2 _] at hz
  rw [tiltB,p.subAt,p.addAt,show p.coeff 2 2 = 0 from (Entry.num p 2).at₂]
  linear_combination hz/2

theorem tilt_four (g : u.Star χ) (h : p.TiltRows) (ht : p.φ u.t₀ = 1)
    (ha : 16*p.slots.a+p.slots.x^2 = 0)
    (le : p.Low 4 u.tiltA) (lb : p.Low 4 u.tiltB) (lz : p.Low 4 u.tiltS) :
    p.coeff 4 u.tiltA = 0 ∧ p.coeff 4 u.tiltS = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have h₁ : p.coeff 1 u.x₀ = 0 := by
    apply p.first_zero p.dx _ (by decide : 1 < 2)
    simp only [rate₀,sub_image,map_mul,g.x,g.t,g.b,g.a]
    norm_num
  have ex : p.Entry u.x₀ 0 p.slots.x (p.coeff 4 u.x₀) := ⟨by rw [p.value,g.x,map_zero],h₁,rfl,rfl⟩
  have a₁ : p.coeff 1 u.a₀ = 0 := by
    have e := le 1 (by decide)
    rw [tiltA,p.addAt,p.mulAt,g.a,map_zero,mul_zero,zero_add,h₁,add_zero,
      map_add,g.x,map_ofNat,add_zero,map_ofNat] at e
    exact (mul_eq_zero.mp e).resolve_right (by norm_num)
  have ea : p.Entry u.a₀ 0 (p.coeff 2 u.a₀) p.slots.a :=
    ⟨by rw [p.value,g.a,map_zero],a₁,rfl,rfl⟩
  have e := (((Entry.num p 4).add ex).mul ea).add ex
  have ep : p.Entry u.tiltB 0 0 (p.coeff 4 u.tiltB) :=
    ⟨lb 0 (by decide),lb 1 (by decide),lb 2 (by decide),rfl⟩
  have hd : p.φ (f.δ u.x₀) = p.φ ((u.x₀+2+u.tiltB)*u.x₀) := by
    rw [p.dx]
    simp only [tiltB,rate₀,sub_image,map_add,map_mul,map_ofNat,ht]
    ring
  have h₄ := (ex.diff.agree (((ex.add (Entry.num p 2)).add ep).mul ex) hd).2
  push_cast at h₄
  have h₂ := e.at₂
  have h₃ := e.at₄
  push_cast at h₂ h₃
  change p.coeff 2 u.tiltA = _ at h₂
  rw [le 2 (by decide)] at h₂
  have hA : p.coeff 4 u.tiltA = 0 := by
    rw [tiltA,h₃]
    linear_combination ha/4+h₄/2-p.slots.x*h₂/4
  have hr : χ (u.thirdRate-u.x₀) = ((12:ℕ):ℂ) := by
    simp only [thirdRate,rate₀,sub_image,map_mul,map_ofNat,g.a,g.b,g.t,g.x]
    norm_num
  have hp := p.lower_zero h.pressure hr 4 (by decide)
  rw [tiltRow,p.addAt,p.addAt,p.prod_at _ le,p.prod_at _ lb,p.prod_at _ lz,hA,
    mul_zero,zero_add] at hp
  simp only [tiltQ,tiltT,spin,sub_image,neg_image,map_add,map_sub,map_neg,map_mul,
    map_pow,map_ofNat,g.a,g.x,g.b,g.s,map_zero] at hp
  exact ⟨hA,by linear_combination -hp/48⟩

theorem tilt_unique (g : u.Star χ) (h : p.TiltRows) (ht : p.φ u.t₀ = 1)
    (hs : p.slots.b = 0) (ha : 16*p.slots.a+p.slots.x^2 = 0) :
    p.φ u.tiltA = 0 ∧ p.φ u.tiltB = 0 ∧ p.φ u.tiltS = 0 := by
  obtain ⟨hE,hZ,hF⟩ := p.tilt_laws g h ht
  exact p.unique hE hZ hF (fun le _ => p.tilt_two g hs le) (p.tilt_four g h ht ha)

end Path

end

end QS.ParticularAlg.Fast.Branch.Signed
