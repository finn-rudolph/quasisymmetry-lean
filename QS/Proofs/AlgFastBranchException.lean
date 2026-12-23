module

public import QS.Proofs.AlgFastBranchLines
public import QS.Proofs.AlgFastBranchThird
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Compare the two exceptional curves with a positive branch.
For each comparison take three polynomial differences E, F, Z.
At their first nonzero coefficient E and Z have rate four.
If both vanish, F has rate two. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} (u : Signed w)

def spin := u.s₀+2*u.b₀

def extraA := (u.t₀+1)*u.a₀-2*(u.t₀-1)
def extraB := (u.t₀+1)*u.b₀-4
def extraS := (u.t₀+1)^2*u.spin+16*(u.t₀-1)

def tiltA := (4+u.x₀)*u.a₀+u.x₀
def tiltB := u.b₀-(2+u.a₀)
def tiltS := u.spin-2*u.a₀*(1-u.a₀)

variable {u} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  {K : Type} [Field K] [Algebra ℂ K] {N : Germ}

namespace Path

variable (p : Path f χ N K)

def Law (z e b : u.horizon) (r : ℕ) : Prop :=
  ∃ c d i j : u.horizon, χ c ≠ 0 ∧ χ d = χ c * r ∧
    (r = 4 → χ i = 0 ∧ χ j = 0) ∧
    p.φ (c*f.δ z) = p.φ (d*z+i*e+j*b)

def Low (n : ℕ) (z : u.horizon) := ∀ m < n, p.coeff m z = 0

theorem at_law {z e b : u.horizon} {n r : ℕ} (h : p.Law z e b r)
    (hz : p.Low n z) (he : p.Low n e) (hb : p.Low n b)
    (hs : r = 4 ∨ p.coeff n e = 0 ∧ p.coeff n b = 0)
    (hr : n ≠ r) : p.coeff n z = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨c,d,i,j,hc,hd,hij,h⟩ := h
  have hf : p.Low n (f.δ z) := fun m hm => by rw [p.diffAt,hz m hm,mul_zero]
  have a : p.coeff n (c*f.δ z) = p.coeff n (d*z+i*e+j*b) := by rw [coeff,coeff,h]
  rw [p.prod_at _ hf,p.diffAt,p.addAt,p.addAt,p.prod_at _ hz,p.prod_at _ he,p.prod_at _ hb,
    hd,map_mul,map_natCast] at a
  have hn : (n:K) - r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  have hc' := (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hc
  suffices algebraMap ℂ K (χ c) * ((n:K)-r) * p.coeff n z = 0 from
    (mul_eq_zero.mp this).resolve_left (mul_ne_zero hc' hn)
  rcases hs with hr|⟨h₁,h₂⟩
  · rw [(hij hr).1,(hij hr).2,map_zero] at a
    linear_combination a
  rw [h₁,h₂] at a
  linear_combination a

theorem unique {e b z : u.horizon}
    (he : p.Law e b z 4) (hz : p.Law z e b 4) (hb : p.Law b e z 2)
    (h₂ : p.Low 2 e → p.Low 2 b → p.coeff 2 z = 0 → p.coeff 2 b = 0)
    (h₄ : p.Low 4 e → p.Low 4 b → p.Low 4 z → p.coeff 4 e = 0 ∧ p.coeff 4 z = 0) :
    p.φ e = 0 ∧ p.φ b = 0 ∧ p.φ z = 0 := by
  have allZero (n : ℕ) : p.coeff n e = 0 ∧ p.coeff n b = 0 ∧ p.coeff n z = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have le : p.Low n e := fun m hm => (ih m hm).1
      have lb : p.Low n b := fun m hm => (ih m hm).2.1
      have lz : p.Low n z := fun m hm => (ih m hm).2.2
      have h : p.coeff n e = 0 ∧ p.coeff n z = 0 := by
        by_cases hn : n = 4
        · subst n; exact h₄ le lb lz
        exact ⟨p.at_law he le lb lz (.inl rfl) hn,p.at_law hz lz le lb (.inl rfl) hn⟩
      refine ⟨h.1,?_,h.2⟩
      by_cases hn : n = 2
      · subst n; exact h₂ le lb h.2
      exact p.at_law hb lb le lz (.inr h) hn
  constructor
  · apply PowerSeries.ext; intro n; rw [map_zero]; exact (allZero n).1
  constructor
  · apply PowerSeries.ext; intro n; rw [map_zero]; exact (allZero n).2.1
  apply PowerSeries.ext; intro n; rw [map_zero]; exact (allZero n).2.2

theorem extra_accel (h : Core f) (hx : p.φ u.x₀ = 0) (hy : p.φ u.y₀ = 0) :
    p.φ (f.δ u.a₀) = p.φ u.radialRate * p.φ u.a₀ ∧
    p.φ (f.δ u.spin) = p.φ (2*u.b₀*u.t₀-6*u.a₀)*p.φ u.spin := by
  have ha := p.da h hx
  rw [radialError,map_add,f.δ.leibniz,show f.δ 4 = 0 from f.δ.map_natCast 4,smul_zero,add_zero,
    smul_eq_mul,f.dy,map_add,map_mul,map_mul p.φ _ u.y₀,hy,mul_zero,add_zero,map_add,map_mul,
    hy,add_zero,map_ofNat] at ha
  constructor
  · apply mul_left_cancel₀ (pos (K := K) 4 (by decide))
    push_cast
    linear_combination ha
  have he : p.φ u.spinError = 16*p.φ u.spin := by
    simp only [spinError,spin,sub_image,map_add,map_mul,map_pow,map_ofNat,hy]
    ring
  have hd : p.φ (f.δ u.spinError) = 16*p.φ (f.δ u.spin) := by
    have hp : u.spinError-16*u.spin ∈ p.P := by
      rw [p.kernel,sub_image,map_mul,map_ofNat,he,sub_self]
    have hh := (p.kernel _).mp (p.curve.stable _ hp)
    rw [sub_diff,f.δ.leibniz,show f.δ 16 = 0 from f.δ.map_natCast 16,smul_zero,add_zero,
      smul_eq_mul,sub_image,map_mul,map_ofNat,sub_eq_zero] at hh
    exact hh
  have hs := p.axis hx h.s
  rw [sub_image,hd,map_add,map_mul,he] at hs
  apply mul_left_cancel₀ (pos (K := K) 16 (by decide))
  push_cast
  simp only [spin,spinRate,coupling,radialError,map_add,neg_image,map_mul,sub_image,map_ofNat,
    map_pow,hy] at hs ⊢
  linear_combination hs

theorem extra_laws (g : u.Star χ) (h : Core f) (hx : p.φ u.x₀ = 0)
    (hy : p.φ u.y₀ = 0) :
    p.Law u.extraA u.extraB u.extraS 4 ∧ p.Law u.extraS u.extraA u.extraB 4 ∧
    p.Law u.extraB u.extraA u.extraS 2 := by
  obtain ⟨ha,hs⟩ := p.extra_accel h hx hy
  let t := u.t₀
  let E := u.extraA
  let F := u.extraB
  have ht : χ t = 1 := g.t
  have he : χ E = 0 := by
    simp only [E,extraA,sub_image,map_mul,map_add,map_ofNat,map_one,g.t,g.a]
    norm_num
  have hb : χ F = 0 := by
    simp only [F,extraB,sub_image,map_mul,map_add,map_ofNat,map_one,g.t,g.b]
    norm_num
  have hc : χ (t+1) ≠ 0 := by rw [map_add,map_one,ht]; norm_num
  refine ⟨⟨t+1,10-2*t-3*E+(2*t-1)*F,2*t^2-6*t+4,0,hc,?_,?_,?_⟩,
    ⟨t+1,-6*E+(4*t-2)*F+4*t+4,96*t-96,-(48*(t-1)^2),hc,?_,?_,?_⟩,
    ⟨t+1,(2*t-1)*F-E+12*t-8,-4,1,hc,?_,by intro h'; contradiction,?_⟩⟩
  · simp only [sub_image,map_add,map_mul,map_ofNat,map_one,ht,he,hb,Nat.cast_ofNat]; norm_num
  · intro _
    simp only [map_add,sub_image,map_mul,map_pow,map_ofNat,ht,map_zero]; norm_num
  · simp only [t,E,F,extraA,extraB,map_add,sub_diff,f.δ.leibniz,smul_eq_mul,
      show f.δ 2 = 0 from f.δ.map_natCast 2,f.dt,f.δ.map_one_eq_zero,map_mul,map_zero,
      map_one,map_ofNat,sub_image,map_pow,ha,radialRate]
    ring
  · simp only [sub_image,neg_image,map_add,map_mul,map_ofNat,map_one,ht,he,hb,Nat.cast_ofNat]
    norm_num
  · intro _
    simp only [neg_image,sub_image,map_mul,map_pow,map_ofNat,ht,map_one]; norm_num
  · simp only [t,E,F,extraS,extraA,extraB,pow_two,map_add,sub_diff,f.δ.leibniz,
      smul_eq_mul,show f.δ 16 = 0 from f.δ.map_natCast 16,f.dt,f.δ.map_one_eq_zero,map_mul,
      map_zero,map_one,map_ofNat,sub_image,neg_image,hs]
    ring
  · simp only [sub_image,map_add,map_mul,map_ofNat,map_one,ht,he,hb,Nat.cast_ofNat]; norm_num
  simp only [t,E,F,extraB,extraA,extraS,map_add,sub_diff,f.δ.leibniz,smul_eq_mul,
    show f.δ 4 = 0 from f.δ.map_natCast 4,f.dt,f.db,rate₀,spin,f.δ.map_one_eq_zero,map_mul,
    map_zero,map_one,map_ofNat,sub_image,map_pow,neg_image]
  ring

theorem extra_unique (g : u.Star χ) (h : Core f) (r : Third f) (hx : p.φ u.x₀ = 0)
    (hy : p.slots.y = 0) (hb : p.slots.b = 0) (ha : p.slots.a = p.slots.v) :
    p.φ u.extraA = 0 ∧ p.φ u.extraB = 0 ∧ p.φ u.extraS = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hz := p.at_rate p.dy (star_y g) hy
  obtain ⟨hE,hZ,hF⟩ := p.extra_laws g h hx hz
  have j := p.jet g h hx
  have h₁ := j.t.add (Entry.num p 1)
  have h₂ := j.t.sub (Entry.num p 1)
  have e := ((h₁.mul j.a).sub ((Entry.num p 2).mul h₂)).at₄
  have b := ((h₁.mul j.b).sub (Entry.num p 4)).at₂
  have z := (((h₁.mul h₁).mul (j.s.add ((Entry.num p 2).mul j.b))).add
    ((Entry.num p 16).mul h₂)).at₄
  push_cast at e b z
  apply p.unique hE hZ hF
  · intro _ _ _
    rw [extraB,b,hy,hb]
    ring
  intro _ _ _
  constructor
  · rw [extraA,e,ha]; ring
  rw [extraS,spin,pow_two,z,ha,hy,hb]
  have hp : 8*p.coeff 4 u.b₀ =
      -3*p.slots.y^2-p.slots.y*p.slots.b+32*p.slots.v-40*p.slots.a := by
    exact p.star_pressure g h r hx
  rw [hy,hb,ha] at hp
  linear_combination hp

end Path

end

end QS.ParticularAlg.Fast.Branch.Signed
