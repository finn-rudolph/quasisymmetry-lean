module

public import QS.Proofs.TransverseCenterAxis
public import QS.Proofs.AlgFastBranchBoundary
public import QS.Proofs.AlgFastBranchSpectrum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two errors on x = 0 evolve triangularly. These polynomial
identities also apply at the specializations of the circle and lines. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

open QS.ParticularAlg.Fast.Branch

noncomputable section

section Laws

variable {A : Type} [CommRing A] [Algebra ℂ A] (w : Chart A) (D : Derivation ℂ A A)

/-- A polynomial identity modulo c and ℓ, including the first-order
consequence for a tangent vector which kills c and ℓ. -/
def Boundary (v : A) := ∃ a b, v = w.c*a+w.l*b

def rate := w.a-w.b*w.t

structure Rules : Prop extends w.Basic D where
  dx : w.Boundary (D w.x-(w.x-w.rate)*w.x)
  dc : D w.c = -w.rate*w.c
  dl : D w.l = 2*(w.x-1)*w.l
  norm : w.c^2 = w.l*w.y*(1-w.t^2)
  q : ∃ d, w.Boundary (8*D w.a + QS.ParticularAlg.Fast.Branch.Signed.qForm w.x w.t w.a w.b w.y d) ∧
    w.Boundary (24*D w.s + QS.ParticularAlg.Fast.Branch.Signed.sForm w.x w.t w.a w.b w.s w.y d (D w.a))

end Laws

variable {A : Type} [CommRing A] [Algebra ℂ A] (w : Chart A) (χ : A →ₐ[ℂ] ℂ)

def errA := 4*w.a+w.y
def errS := 16*w.s-((4*w.y-32)*w.b-w.t*(w.y^2+16*w.y))
def errQ := 16*(w.b-2*w.t)^2-((3*w.y^2+16*w.y+32)*w.t^2-2*(w.y+4)^2)
def speedA := w.b*w.t-3*w.a+2
def speedS := 2*w.b*w.t+w.y
def link := -w.t*w.a*w.y-w.t*w.y^2-12*w.t*w.y-48*w.b+3*w.y*w.b-24*w.s

def AxisIdeal (v : A) := ∃ i j k, v = i*w.x+j*w.c+k*w.l

structure Rim : Prop where
  x : χ w.x = 0
  t : χ w.t ^ 2 = -1
  a : χ w.a = 0
  b : χ w.b = 0
  s : χ w.s = 0
  y : χ w.y = 0
  c : χ w.c = 0
  l : χ w.l = 0

structure Side (γ : ℂ) : Prop where
  x : χ w.x = 0
  t : χ w.t = 1
  a : χ w.a = 1
  b : χ w.b = γ
  s : χ w.s = (1-γ)*γ
  y : χ w.y = -4
  c : χ w.c = 0
  l : χ w.l = 0

def Secondary := w.Rim χ ∨ w.Side χ 1 ∨ w.Side χ 2 ∨ w.Side χ 3
def Site := w.Star χ ∨ w.Secondary χ

variable {w χ} {D : Derivation ℂ A A} {v : A}

theorem induction (w : Chart A) (P : A → Prop)
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ x y, P x → P y → P (x*y))
    (base : ∀ c, P (algebraMap ℂ A c))
    (x : P w.x) (t : P w.t) (a : P w.a) (b : P w.b)
    (s : P w.s) (y : P w.y) (c : P w.c) (l : P w.l) : ∀ z, P z := by
  intro z
  have hz : z ∈ Algebra.adjoin ℂ ({w.x,w.t,w.a,w.b,w.s,w.y,w.c,w.l} : Set A) := by
    rw [w.gen]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  | algebraMap c => exact base _
  | add _ _ _ _ ih jh => exact add _ _ ih jh
  | mul _ _ _ _ ih jh => exact mul _ _ ih jh

theorem Rules.core (f : w.Rules D) :
    w.AxisIdeal (2*(D w.errA - w.speedA*w.errA)) ∧
    w.AxisIdeal (6*(D w.errS - (w.speedS*w.errS+w.link*w.errA))) := by
  obtain ⟨d,⟨i,j,ha⟩,⟨k,l,hs⟩⟩ := f.q
  unfold QS.ParticularAlg.Fast.Branch.Signed.qForm at ha
  unfold QS.ParticularAlg.Fast.Branch.Signed.sForm at hs
  constructor
  · refine ⟨4*(w.a+1)+2*w.y-d*w.x*w.y,i,j,?_⟩
    rw [errA,map_add,D.leibniz,show D 4 = 0 from D.map_natCast 4,f.dy,smul_eq_mul,smul_eq_mul,speedA]
    linear_combination ha
  let K := 3*w.t*w.y-24*w.b-48*w.t
  let Q := -4*(w.a+1)+w.y*(-6+d*w.x)
  let S := w.y*(18*d*w.t*w.x+6*(w.b-w.a*w.t)-132*w.t)-120*w.t*w.a+84*(w.b-w.a*w.t)+
    60*(w.b*w.x+(w.s+2*w.a*w.b))-w.t*(48+60*w.x)
  refine ⟨-12*w.y*(-4*w.b+w.t*(2*w.y+16))-4*S-K*Q,4*k+K*i,4*l+K*j,?_⟩
  simp only [errS,speedS,errA,link,pow_two,map_sub,map_add,D.leibniz,smul_eq_mul,
    f.db,f.dt,f.dy,show D 4 = 0 from D.map_natCast 4,show D 16 = 0 from D.map_natCast 16,
    show D 32 = 0 from D.map_natCast 32,S,Q,K]
  linear_combination 4*hs + (3*w.t*w.y-24*w.b-48*w.t)*ha

theorem Site.x (g : w.Site χ) : χ w.x = 0 := by
  rcases g with h|h|h|h|h <;> exact h.x
theorem Site.c (g : w.Site χ) : χ w.c = 0 := by
  rcases g with h|h|h|h|h <;> exact h.c
theorem Site.l (g : w.Site χ) : χ w.l = 0 := by
  rcases g with h|h|h|h|h <;> exact h.l

theorem AxisIdeal.zero (h : w.AxisIdeal v) (g : w.Site χ) : χ v = 0 := by
  obtain ⟨i,j,k,rfl⟩ := h
  simp [g.x,g.c,g.l]

theorem Site.err (g : w.Site χ) : χ w.errA = 0 := by
  rcases g with h|h|h|h|h <;> norm_num [errA,map_ofNat,h.a,h.y]

theorem Site.spin (g : w.Site χ) : χ w.speedS * χ w.errS = 0 := by
  rcases g with h|h|h|h|h <;>
    simp only [speedS,errS,map_add,map_mul,map_sub,map_pow,map_ofNat,h.t,h.b,h.s,h.y] <;> ring

theorem Site.stationary (g : w.Site χ) (f : w.Rules D) : ∀ a, χ (D a) = 0 := by
  have ht : χ (D w.t) = 0 := by
    rw [f.dt,map_mul,map_sub,map_pow,map_one]
    rcases g with h|h|h|h|h <;> rw [h.t,h.b] <;> ring
  have hb : χ (D w.b) = 0 := by
    rw [f.db,map_sub,map_mul,map_sub,map_mul]
    rcases g with h|h|h|h|h <;> rw [h.s,h.a,h.b] <;> try rw [h.t]
    all_goals ring
  have hy : χ (D w.y) = 0 := by
    rw [f.dy,map_mul,map_mul,map_sub,map_sub,map_one,g.x]
    rcases g with h|h|h|h|h <;> rw [h.a,h.y] <;> ring
  have ha := f.core.1.zero g
  have hs := f.core.2.zero g
  rw [map_mul,map_ofNat,map_sub,map_mul,g.err,mul_zero,sub_zero] at ha
  rw [map_mul,map_ofNat,map_sub,map_add,map_mul,map_mul,g.spin,g.err,mul_zero,add_zero,sub_zero] at hs
  simp only [errA,errS,pow_two,map_sub,map_add,D.leibniz,smul_eq_mul,map_mul,ht,hb,hy,
    show D 4 = 0 from D.map_natCast 4,show D 16 = 0 from D.map_natCast 16,
    show D 32 = 0 from D.map_natCast 32,map_zero,map_ofNat] at ha hs
  refine w.induction (fun x => χ (D x) = 0) ?_ ?_ ?_ ?_ ht ?_ hb ?_ hy ?_ ?_
  · intro x y a b; rw [map_add,map_add,a,b,add_zero]
  · intro x y a b
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,a,b]
    ring
  · intro c; rw [D.map_algebraMap,map_zero]
  · obtain ⟨i,j,h⟩ := f.dx
    rw [sub_eq_iff_eq_add.mp h,map_add,map_add,map_mul,map_mul,map_mul,g.x,g.c,g.l]
    ring
  · linear_combination ha/8
  · linear_combination hs/96
  · rw [f.dc,map_mul,g.c,mul_zero]
  rw [f.dl,map_mul,g.l,mul_zero]

variable [IsDomain A] [Algebra.FiniteType ℂ A]

theorem residue (χ : A →ₐ[ℂ] ℂ) (x : A) : ∃ c, x-algebraMap ℂ A c ∈ RingHom.ker χ :=
  ⟨χ x,by rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _⟩

def Site.fixed (g : w.Site χ) (f : w.Rules D) (dim : Two A) : Fixed A where
  m := RingHom.ker χ
  D := D
  stable := fun x _ => g.stationary f x
  residue := residue χ
  finite := by
    obtain ⟨_,h⟩ := dim.bound _ (residue χ)
    exact fun n => (h n).1

theorem Site.surface (g : w.Site χ) (f : w.Rules D) (dim : Two A) : (g.fixed f dim).Surface := by
  obtain ⟨C,h⟩ := dim.bound _ (residue χ)
  exact ⟨C,fun n => (h n).2⟩

theorem Site.saddle (g : w.Site χ) (f : w.Rules D) (dim : Two A)
    (rates : (g.fixed f dim).IntegralRates) (hl : w.l ≠ 0) (hy : w.y ≠ 0) (ht : w.t-1 ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (a : Fixed.Arc (g.fixed f dim) K),
      a.φ w.c = 0 ∧ a.φ w.l = 0 := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  let p := g.fixed f dim
  let fall : p.Falling w.l := ⟨hl,2*(w.x-1),-2,by norm_num,f.dl,by
    change χ _ = 0
    rw [map_sub,map_mul,map_ofNat,map_sub,g.x,map_one,χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply]; ring⟩
  have choice : χ w.a = 0 ∨ (χ w.t = 1 ∧ 0 < (χ w.b).re) := by
    rcases g with h|h|h|h|h
    · exact .inl h.a
    · exact .inl h.a
    all_goals exact .inr ⟨h.t,by rw [h.b]; norm_num⟩
  have rise : Nonempty p.Rising := by
    have hm : p.m ≠ ⊤ := (RingHom.ker_isPrime χ).ne_top
    rcases choice with ha|⟨he,hb⟩
    · refine ⟨⟨hm,w.y,hy,2*(1-w.x-w.a),2,by norm_num,f.dy,?_⟩⟩
      change χ _ = 0
      rw [map_sub,map_mul,map_ofNat,map_sub,map_sub,g.x,ha,map_one,χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply]; ring
    refine ⟨⟨hm,w.t-1,ht,w.b*(w.t+1),2*χ w.b,by simpa using hb,?_,?_⟩⟩
    · change D _ = _
      rw [map_sub,f.dt,D.map_one_eq_zero]; ring
    change χ _ = 0
    rw [map_sub,map_mul,map_add,he,map_one,χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply]; ring
  obtain ⟨r⟩ := rise
  obtain ⟨K,hK,aK,⟨a⟩⟩ := Fixed.saddle (g.surface f dim) rates r fall
  have e := congrArg a.φ f.norm
  rw [map_pow,map_mul,map_mul,a.vanish fall,zero_mul,zero_mul] at e
  exact ⟨K,hK,aK,a,eq_zero_of_pow_eq_zero e,a.vanish fall⟩

end
end QS.RankTransverse.V.Fast.Angle.Chart
