module

public import QS.Proofs.AlgFastBranchBoundary
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Truncated computations at the star. The cubic coefficient can
be left unspecified because the linear coefficient vanishes. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

noncomputable section

variable {w : Polar} {u : Signed w} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  {K : Type} [Field K] [Algebra ℂ K] {N : Germ} {p : Path f χ N K}

structure Entry (p : Path f χ N K) (z : u.horizon) (a b c : K) : Prop where
  at₀ : p.coeff 0 z = a
  at₁ : p.coeff 1 z = 0
  at₂ : p.coeff 2 z = b
  at₄ : p.coeff 4 z = c

namespace Entry

variable {z z' : u.horizon} {a b c a' b' c' : K}
    (hz : p.Entry z a b c) (hz' : p.Entry z' a' b' c')

include hz hz' in
theorem add : p.Entry (z+z') (a+a') (b+b') (c+c') := by
  constructor <;> simp only [coeff,map_add] <;>
    first | exact congrArg₂ (·+·) hz.at₀ hz'.at₀ |
      exact congrArg₂ (·+·) hz.at₂ hz'.at₂ | exact congrArg₂ (·+·) hz.at₄ hz'.at₄ |
      exact (congrArg₂ (·+·) hz.at₁ hz'.at₁).trans (zero_add _)

include hz hz' in
theorem sub : p.Entry (z-z') (a-a') (b-b') (c-c') := by
  constructor <;> simp only [coeff,sub_image,map_sub] <;>
    first | exact congrArg₂ (·-·) hz.at₀ hz'.at₀ |
      exact congrArg₂ (·-·) hz.at₂ hz'.at₂ | exact congrArg₂ (·-·) hz.at₄ hz'.at₄ |
      exact (congrArg₂ (·-·) hz.at₁ hz'.at₁).trans (sub_self _)

include hz hz' in
theorem mul : p.Entry (z*z') (a*a') (a*b'+b*a') (a*c'+b*b'+c*a') := by
  obtain ⟨e₀,e₁,e₂,e₄⟩ := hz
  obtain ⟨h₀,h₁,h₂,h₄⟩ := hz'
  unfold coeff at e₀ e₁ e₂ e₄ h₀ h₁ h₂ h₄
  have A₀ : Finset.HasAntidiagonal.antidiagonal (0:ℕ) = {(0,0)} := by rfl
  have A₁ : Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} := by rfl
  have A₂ : Finset.HasAntidiagonal.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := by rfl
  have A₄ : Finset.HasAntidiagonal.antidiagonal (4:ℕ) = {(0,4),(1,3),(2,2),(3,1),(4,0)} := by rfl
  constructor <;>
    simp [coeff,map_mul,PowerSeries.coeff_mul,A₀,A₁,A₂,A₄,Finset.sum_insert,
      e₀,e₁,e₂,e₄,h₀,h₁,h₂,h₄,add_assoc]

theorem num (p : Path f χ N K) (n : ℕ) : p.Entry (n:u.horizon) n 0 0 := by
  have e : p.φ (n:u.horizon) = PowerSeries.C (n:K) := by
    rw [map_natCast,map_natCast]
  constructor <;> simp only [coeff,e,PowerSeries.coeff_C] <;> norm_num

include hz in
theorem diff : p.Entry (f.δ z) 0 (2*b) (4*c) := by
  have h (n : ℕ) : p.coeff n (f.δ z) = (n:K)*p.coeff n z := p.deriv z n
  constructor <;> rw [h] <;> simp only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,hz.at₁,
    hz.at₂,hz.at₄,mul_zero]

include hz hz' in
theorem agree (he : p.φ z = p.φ z') : b = b' ∧ c = c' := by
  refine ⟨hz.at₂.symm.trans (Eq.trans ?_ hz'.at₂),hz.at₄.symm.trans (Eq.trans ?_ hz'.at₄)⟩
  all_goals rw [coeff,coeff,he]

end Entry

variable (p : Path f χ N K)

theorem lower_zero {z r : u.horizon} (hd : p.φ (f.δ z) = p.φ r * p.φ z)
    {i : ℕ} (hr : χ r = i) : ∀ n < i, p.coeff n z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_contra he
    have hh := p.resonant hd (fun m hm => ih _ hm (hm.trans hn)) he
    exact hn.ne (Nat.cast_injective (hh.symm.trans hr))

theorem first_zero {z r : u.horizon} (hd : p.φ (f.δ z) = p.φ r * p.φ z)
    {i : ℕ} (hr : χ r = i) (hi : 1 < i) : p.coeff 1 z = 0 :=
  p.lower_zero hd hr _ hi

theorem point_moving (g : u.Star χ) (hx : p.slots.x = 0) : p.φ u.x₀ = 0 := by
  apply p.at_rate p.dx _ (show p.coeff 2 u.x₀ = 0 from hx)
  rw [rate₀,sub_image,sub_image,map_mul,g.x,g.t,g.b,g.a]
  norm_num

theorem star_r (g : u.Star χ) : χ u.radialRate = ((4:ℕ):ℂ) := by
  rw [radialRate,map_add,sub_image,map_mul,map_mul,map_ofNat,map_ofNat,g.a,g.t,g.b]
  norm_num

theorem star_l (g : u.Star χ) : χ u.spinRate = ((4:ℕ):ℂ) := by
  rw [spinRate,map_add,map_mul,map_mul,map_ofNat,g.y,g.t,g.b]
  norm_num

theorem star_y (g : u.Star χ) : χ (2*(1-u.x₀-u.a₀)) = ((2:ℕ):ℂ) := by
  rw [map_mul,map_ofNat,sub_image,sub_image,map_one,g.x,g.a]
  norm_num

theorem star_t (g : u.Star χ) : χ (u.b₀*(u.t₀+1)) = ((4:ℕ):ℂ) := by
  rw [map_mul,map_add,map_one,g.t,g.b]
  norm_num

theorem addAt (n : ℕ) (z w : u.horizon) :
    p.coeff n (z+w) = p.coeff n z+p.coeff n w := by rw [coeff,map_add,map_add]; rfl

theorem subAt (n : ℕ) (z w : u.horizon) :
    p.coeff n (z-w) = p.coeff n z-p.coeff n w := by rw [coeff,sub_image,map_sub]; rfl

theorem mulAt (a b : u.horizon) :
    p.coeff 1 (a*b) = p.coeff 1 a * algebraMap ℂ K (χ b) +
      p.coeff 1 b * algebraMap ℂ K (χ a) := by
  rw [← p.value,← p.value]
  unfold coeff
  rw [map_mul,PowerSeries.coeff_one_mul,PowerSeries.coeff_zero_eq_constantCoeff]

theorem scaleAt (n : ℕ) (c : ℕ) (z : u.horizon) :
    p.coeff n (c*z) = c*p.coeff n z := by rw [coeff,map_mul,map_natCast,
      ← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]; rfl

theorem diffAt (n : ℕ) (z : u.horizon) :
    p.coeff n (f.δ z) = n*p.coeff n z := p.deriv z n

theorem first_spin (g : u.Star χ) (h : Core f) (hx : p.φ u.x₀ = 0) :
    p.coeff 1 u.spinError = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have he := congrArg (PowerSeries.coeff 1) (p.axis hx h.s)
  change p.coeff 1 _ = PowerSeries.coeff 1 0 at he
  have hz : χ u.spinError = 0 := by
    simp only [spinError,sub_image,map_mul,map_pow,map_add,map_ofNat,g.s,g.t,g.b,g.y]
    norm_num
  have hr := p.first_zero (p.da h hx) (star_r g) (by decide)
  rw [p.subAt,p.diffAt,p.addAt,p.mulAt,p.mulAt,hr,Site.a (.inl g),hz,star_l g,
    map_zero,map_natCast,map_zero] at he
  push_cast at he
  linear_combination -he/3

theorem star_low (g : u.Star χ) (h : Core f) (hx : p.φ u.x₀ = 0) :
    p.coeff 1 u.a₀ = 0 ∧ p.coeff 1 u.b₀ = 0 ∧ p.coeff 1 u.s₀ = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hy := p.first_zero p.dy (star_y g) (by decide)
  have ht := p.first_zero p.dt (star_t g) (by decide)
  rw [p.subAt,show p.coeff 1 1 = 0 by simp [coeff,PowerSeries.coeff_one],sub_zero] at ht
  have ha := p.first_zero (p.da h hx) (star_r g) (by decide)
  have a₁ : p.coeff 1 u.a₀ = 0 := by
    rw [radialError,p.addAt,show p.coeff 1 (4*u.a₀) = 4*p.coeff 1 u.a₀ from p.scaleAt 1 4 _,hy] at ha
    linear_combination ha/4
  have hb := p.diffAt 1 u.b₀
  rw [f.db,rate₀,p.subAt,p.mulAt,p.subAt,p.mulAt,a₁,ht,sub_image,
    map_mul,g.t,g.b,g.a,map_sub,map_mul,map_zero,map_one,map_ofNat] at hb
  have hs := p.first_spin g h hx
  have cn (n : ℕ) : p.coeff 1 n = 0 := (Entry.num p n).at₁
  simp only [spinError,pow_two,p.addAt,p.subAt,p.mulAt,ht,hy,
    show p.coeff 1 4 = 0 from cn 4,show p.coeff 1 16 = 0 from cn 16,
    show p.coeff 1 32 = 0 from cn 32,map_add,sub_image,map_mul,map_ofNat,map_sub,
    g.y,g.b,g.t,g.s,map_one,map_zero] at hs
  push_cast at hb
  exact ⟨a₁,by linear_combination hb - hs/16,by linear_combination -2*hb + 3*hs/16⟩

end

end QS.ParticularAlg.Fast.Branch.Signed.Path

/-! Once x vanishes, the entire fourth-order resonance reduces
to the b slot from the third row. -/

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

noncomputable section

variable {w : Polar} {u : Signed w} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  {K : Type} [Field K] [Algebra ℂ K] {N : Germ} (p : Path f χ N K)

structure StarJet : Prop where
  y : p.Entry u.y₀ 0 p.slots.y (p.slots.y^2/4)
  a : p.Entry u.a₀ 0 (-p.slots.y/4) p.slots.a
  t : p.Entry u.t₀ 1 0 p.slots.v
  b : p.Entry u.b₀ 2 (-p.slots.b/2-p.slots.y/4) (p.coeff 4 u.b₀)
  s : p.Entry u.s₀ (-4) p.slots.b
    (2*p.slots.a-p.slots.y/4*(-p.slots.b/2-p.slots.y/4)-4*p.slots.v-
      (-p.slots.b/2-p.slots.y/4)^2)

theorem zeroEntry {z : u.horizon} (hz : p.φ z = 0) : p.Entry z 0 0 0 := by
  constructor <;> simp only [coeff,hz,map_zero]

theorem jet (g : u.Star χ) (h : Core f) (hx : p.φ u.x₀ = 0) : p.StarJet := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ht : p.Entry u.t₀ 1 0 p.slots.v := by
    have h₁ := p.lower_zero p.dt (star_t g) 1 (by decide)
    have h₂ := p.lower_zero p.dt (star_t g) 2 (by decide)
    rw [p.subAt,show p.coeff 1 1 = 0 by simp [coeff,PowerSeries.coeff_one],sub_zero] at h₁
    rw [p.subAt,show p.coeff 2 1 = 0 by simp [coeff,PowerSeries.coeff_one],sub_zero] at h₂
    exact ⟨by rw [p.value,g.t,map_one],h₁,h₂,rfl⟩
  obtain ⟨a₁,b₁,s₁⟩ := p.star_low g h hx
  have ha : p.Entry u.a₀ 0 (-p.slots.y/4) p.slots.a := by
    have hh := p.lower_zero (p.da h hx) (star_r g) 2 (by decide)
    rw [radialError,p.addAt,show p.coeff 2 (4*u.a₀) = 4*p.coeff 2 u.a₀ from p.scaleAt 2 4 _] at hh
    refine ⟨by rw [p.value,g.a,map_zero],a₁,?_,rfl⟩
    change _ = -p.coeff 2 u.y₀/4
    linear_combination hh/4
  have hy : p.Entry u.y₀ 0 p.slots.y (p.slots.y^2/4) := by
    have hy₀ : p.Entry u.y₀ 0 p.slots.y (p.coeff 4 u.y₀) :=
      ⟨by rw [p.value,g.y,map_zero],p.first_zero p.dy (star_y g) (by decide),rfl,rfl⟩
    have hy₁ := ((Entry.num p 2).mul (((Entry.num p 1).sub (p.zeroEntry hx)).sub ha)).mul hy₀
    have hh := (hy₀.diff.agree hy₁ (by rw [f.dy]; push_cast; rfl)).2
    push_cast at hh
    exact ⟨hy₀.at₀,hy₀.at₁,rfl,by linear_combination hh/2⟩
  have hb : p.Entry u.b₀ 2 (p.coeff 2 u.b₀) (p.coeff 4 u.b₀) :=
    ⟨by rw [p.value,g.b,map_ofNat],b₁,rfl,rfl⟩
  have hs : p.Entry u.s₀ (-4) p.slots.b (p.coeff 4 u.s₀) :=
    ⟨by rw [p.value,g.s,map_neg,map_ofNat],s₁,rfl,rfl⟩
  have hr := hs.sub ((ha.sub (hb.mul ht)).mul hb)
  obtain ⟨he,hq⟩ := hb.diff.agree hr (by rw [f.db]; rfl)
  have b₂ : p.coeff 2 u.b₀ = -p.slots.b/2-p.slots.y/4 := by linear_combination -he/2
  rw [b₂] at hq hb
  refine ⟨hy,ha,ht,hb,hs.at₀,hs.at₁,rfl,?_⟩
  linear_combination -hq

def pivot := 8*p.coeff 4 u.b₀ =
  -3*p.slots.y^2-p.slots.y*p.slots.b+32*p.slots.v-40*p.slots.a

theorem radial_four (j : p.StarJet) :
    4*p.coeff 4 u.radialError = 16*p.slots.a+p.slots.y^2 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have he := (((Entry.num p 4).mul j.a).add j.y).at₄
  change p.coeff 4 u.radialError = _ at he
  push_cast at he
  rw [he]
  ring

theorem spin_four (j : p.StarJet) (hp : p.pivot) :
    p.coeff 4 u.spinError =
      -8*(16*p.slots.a+p.slots.y^2)+4*p.slots.discr := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have he := (((Entry.num p 16).mul j.s).sub
    (((((Entry.num p 4).mul j.y).sub (Entry.num p 32)).mul j.b).sub
      (j.t.mul ((j.y.mul j.y).add ((Entry.num p 16).mul j.y))))).at₄
  push_cast at he
  rw [spinError,pow_two,he,Slots.discr]
  unfold pivot at hp
  linear_combination 4*hp

theorem conic_four (j : p.StarJet) :
    p.coeff 4 u.quadError = -4*p.slots.discr := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hb := j.b.sub ((Entry.num p 2).mul j.t)
  have hy := j.y.add (Entry.num p 4)
  have h₁ := (((Entry.num p 3).mul (j.y.mul j.y)).add
    ((Entry.num p 16).mul j.y)).add (Entry.num p 32)
  have he := (((Entry.num p 16).mul (hb.mul hb)).sub
    ((h₁.mul (j.t.mul j.t)).sub ((Entry.num p 2).mul (hy.mul hy)))).at₄
  simp only [quadError,pow_two]
  push_cast at he
  rw [he,Slots.discr]
  ring

end

end QS.ParticularAlg.Fast.Branch.Signed.Path
