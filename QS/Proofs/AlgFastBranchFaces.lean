module

public import QS.Proofs.AlgFastBranchDirection
public import QS.Proofs.AlgFastBranchTransfer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Principal faces at unit generic curvature. Small means strict
positive order, including zero. The residue field of a place need
not be the complex numbers. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open LaurentSeries MomentField

noncomputable section

namespace Place

variable {k G x y : Germ} {v : Place k G}

theorem Small.prime (h : v.Small (x*y)) : v.Small x ∨ v.Small y := by
  by_cases hx : x = 0
  · exact .inl (.inl hx)
  by_cases hy : y = 0
  · exact .inr (.inl hy)
  have he := h.resolve_left (mul_ne_zero hx hy)
  rw [v.order.mul _ _ hx hy] at he
  by_cases h₁ : 0 < v.o x
  · exact .inl (.inr h₁)
  exact .inr (.inr (lt_of_lt_of_le he (add_le_of_nonpos_left (le_of_not_gt h₁))))

theorem Small.times (h : v.Small x) (c : Germ) (hc : c ∈ base k) : v.Small (c*x) :=
  h.scale (v.bounded hc)

theorem Small.two (h : v.Small x) : v.Small (2*x) := h.times _ (ofNat_mem _ _)

theorem Small.square (h : v.Small (x^2)) : v.Small x := by
  rw [sq] at h
  exact h.prime.elim id id

theorem root (h : v.Small (1+x^2)) : ∃ j : ℂ, j^2 = -1 ∧ v.At x (-j) := by
  let i := algebraMap ℂ Germ Complex.I
  have hi : i^2 = -1 := by unfold i; rw [← map_pow,Complex.I_sq,map_neg,map_one]
  rw [show 1+x^2 = (x- -i)*(x-i) by linear_combination hi] at h
  rcases h.prime with h|h
  · exact ⟨Complex.I,Complex.I_sq,by rw [At,map_neg]; exact h⟩
  exact ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],by rw [neg_neg]; exact h⟩

end Place

variable {w : Polar}

structure FiniteFace (w : Polar) (v : Place w.k w.G) : Prop where
  hp : w.p ≠ 0
  pole : v.Small w.c
  x : OrdGe v.o w.x 0
  t : OrdGe v.o w.v 0
  a : OrdGe v.o w.a 0
  b : OrdGe v.o w.B 0
  s : OrdGe v.o w.S 0

structure Angle (w : Polar) (v : Place w.k w.G) : Prop where
  x : v.Small w.x
  a : v.Small w.a
  s : v.Small (w.S+2*w.B)
  eq : v.Small ((w.B+2*w.v)^2-2*(1+w.v^2))

structure Isotropic (v : Place w.k w.G) (u : Signed w) : Prop where
  t : v.At w.v (-u.j)
  b : v.Small (w.B-u.J*(w.a+2))
  s : v.Small (w.S-u.J*(w.x*(1+w.a)/2+2*w.a-2*w.a^2-4))
  conic : v.Small (4*w.a+w.a*w.x+w.x)

structure Station (w : Polar) (v : Place w.k w.G) (x a t : ℂ) : Prop where
  xval : v.At w.x x
  aval : v.At w.a a
  tval : v.At (w.v^2) t
  b : v.Small w.B
  s : v.Small w.S

structure Isolated (w : Polar) (v : Place w.k w.G) : Prop where
  hT : w.T ≠ 0
  pole : v.Small w.T⁻¹
  x : v.Small (w.X/w.T)
  p : v.Small (w.p/w.T)
  a : v.Small (w.α/w.T)
  b : v.Small (w.β/w.T)
  s : v.Small (derivative ℂ w.β/w.T^2)

structure LargeTilt (w : Polar) (v : Place w.k w.G) : Prop where
  hX : w.X ≠ 0
  pole : v.Small w.X⁻¹
  t : v.Small (w.T/w.X)
  p : v.Small (w.p/w.X)
  a : v.Small (w.α/w.X)
  b : v.Small (w.β/w.X)
  s : v.Small (derivative ℂ w.β/w.X^2)

structure Vertical (w : Polar) (v : Place w.k w.G) (ρ : Germ) : Prop where
  nonzero : ρ ≠ 0
  pole : v.Small ρ⁻¹
  x : v.Small (w.X/ρ)
  t : v.Small (w.T/ρ)
  p : v.Small (w.p/ρ)
  a : OrdGe v.o (w.α/ρ) 0
  b : OrdGe v.o (w.β/ρ) 0
  s : OrdGe v.o (derivative ℂ w.β/ρ^2) 0
  eq : v.Small ((derivative ℂ w.β/ρ^2)^2+4*(w.α/ρ)^4)

inductive Face (w : Polar) (v : Place w.k w.G) : Prop
  | angle : FiniteFace w v → Angle w v → Face w v
  | iso (u : Signed w) : FiniteFace w v → Isotropic v u → Face w v
  | stationary : FiniteFace w v →
      (Station w v 0 (2/3) (-145/117) ∨ Station w v 1 1 0) → Face w v
  | isolated : Isolated w v → Face w v
  | tilt : LargeTilt w v → Face w v
  | alpha : Vertical w v w.α → Face w v
  | beta : Vertical w v w.β → v.Small (w.α/w.β) → Face w v

end

end QS.ParticularAlg.Fast.Branch

/-! Two faces meet at the desired point. On A it suffices to
have isotropic norm, on I it suffices to have vanishing tilt. -/

namespace QS.ParticularAlg.Fast.Branch

open MomentField

noncomputable section

variable {w : Polar} {v : Place w.k w.G} {u : Signed w}

theorem Angle.direction (f : FiniteFace w v) (g : Angle w v)
    (h : v.Small (1+w.v^2)) : ∃ u : Signed w, Direction v u := by
  obtain ⟨j,hj,ht⟩ := Place.root h
  let u : Signed w := ⟨f.hp,j,hj⟩
  have hb := (g.eq.add h.two)
  rw [sub_add_cancel] at hb
  have ht' : v.Small (w.v- -u.J) := by
    rw [Place.At,map_neg] at ht
    exact ht
  have hb' := hb.square.sub ht'.two
  rw [show w.B+2*w.v-2*(w.v- -u.J) = w.B-2*u.J by ring] at hb'
  refine ⟨u,f.pole,g.x,g.a,ht,?_,?_⟩
  · rw [Place.At,map_mul,map_ofNat]; exact hb'
  rw [Place.At,map_mul,map_neg,map_ofNat]
  have hs := g.s.sub hb'.two
  rw [show w.S+2*w.B-2*(w.B-2*u.J) = w.S- -4*u.J by ring] at hs
  exact hs

theorem Isotropic.direction (f : FiniteFace w v) (g : Isotropic v u)
    (h : v.Small w.x) : Direction v u := by
  have ha := (g.conic.sub h).sub (h.scale f.a)
  rw [add_sub_cancel_right,add_sub_cancel_right] at ha
  have ha' := ha.times (4:Germ)⁻¹ (inv_mem (ofNat_mem _ _))
  have hn : (4:Germ) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℂ Germ)]
    exact (map_ne_zero_iff _ (algebraMap ℂ Germ).injective).mpr (by norm_num)
  rw [inv_mul_cancel_left₀ hn] at ha'
  have hj : u.J ∈ base w.k := (base w.k).algebraMap_mem _
  refine ⟨f.pole,h,ha',g.t,?_,?_⟩
  · rw [Place.At,map_mul,map_ofNat]
    have hb := g.b.add (ha'.times _ hj)
    rw [show w.B-u.J*(w.a+2)+u.J*w.a = w.B-2*u.J by ring] at hb
    exact hb
  have h₀ := h.scale (v.order.ge_add (v.bounded (one_mem _)) f.a)
  have h₁ := h₀.times (2:Germ)⁻¹ (inv_mem (ofNat_mem _ _))
  have h₂ := (h₁.add ha'.two).sub (ha'.scale f.a).two
  have h₃ := g.s.add (h₂.times _ hj)
  rw [Place.At,map_mul,map_neg,map_ofNat]
  rw [show w.S-u.J*(w.x*(1+w.a)/2+2*w.a-2*w.a^2-4)+
    u.J*(2⁻¹*((1+w.a)*w.x)+2*w.a-2*(w.a*w.a)) = w.S- -4*u.J by ring] at h₃
  exact h₃

end

end QS.ParticularAlg.Fast.Branch

/-! Apply the common pole estimate directly in the original place,
before specializing the scaled derivative. -/

namespace QS.ParticularAlg.Fast.Branch

open MomentField LaurentSeries

noncomputable section

namespace Place

variable {k G x y : Germ} (v : Place k G)

def V : ValuationSubring Germ where
  carrier := {x | OrdGe v.o x 0}
  zero_mem' := OrdGe.zero _
  one_mem' := OrdGe.of_eq v.order.one
  neg_mem' := v.order.ge_neg
  add_mem' := v.order.ge_add
  mul_mem' := fun hx hy => (v.order.ge_mul hx hy).mono (by norm_num)
  mem_or_inv_mem' := by
    intro x
    by_cases h : x = 0
    · exact .inl (.inl h)
    rcases le_total 0 (v.o x) with h'|h'
    · exact .inl (.inr h')
    exact .inr (.inr (by rw [v.order.inv h]; exact neg_nonneg.mpr h'))

theorem small_iff : v.Small x ↔ v.V.valuation x < 1 := by
  by_cases hx : x = 0
  · rw [hx,map_zero]; exact iff_of_true (.inl rfl) zero_lt_one
  have hn := inv_ne_zero hx
  have hv := v.V.valuation.pos_iff.mpr hx
  rw [← one_lt_inv₀ hv,← map_inv₀,← not_le,
    v.V.valuation_le_one_iff]
  change x = 0 ∨ 0 < v.o x ↔ ¬ (x⁻¹ = 0 ∨ 0 ≤ v.o x⁻¹)
  rw [v.order.inv hx]
  simp [hx,hn]

variable {v}

theorem At.bounded {a : ℂ} (h : v.At x a) : OrdGe v.o x 0 := by
  have hh : v.Small (x-algebraMap ℂ Germ a) := h
  simpa only [sub_add_cancel] using v.order.ge_add hh.bounded
    (v.bounded ((base k).algebraMap_mem a))

theorem At.zero {a : ℂ} (h : v.At x a) (hx : v.Small x) : a = 0 := by
  have he := hx.sub h
  rw [sub_sub_cancel] at he
  exact (map_eq_zero_iff _ (algebraMap ℂ Germ).injective).mp
    (he.unique ((base k).algebraMap_mem a))

theorem scaled {N c H : Germ} (hv : PoleBound N) (hc : v.Small c)
    (hh : OrdGe v.o H 0) (hf : OrdGe v.o (H*N) 0) :
    v.Small (H*(c*derivative ℂ N)) := by
  rw [mul_left_comm,v.small_iff]
  exact scaled_small hv v.V.valuation
    (fun a => (v.V.valuation_le_one_iff _).mpr (v.bounded ((base k).algebraMap_mem a)))
    (v.small_iff.mp hc) ((v.V.valuation_le_one_iff _).mpr hh)
    ((v.V.valuation_le_one_iff _).mpr hf)

end Place

variable {w : Polar} {v : Place w.k w.G} {N : Germ}

structure Leading (w : Polar) (v : Place w.k w.G) (N : Germ) (a f : ℂ) : Prop where
  top : v.At (w.c^7*N) f
  diff : v.At (w.c^7*w.D N) (7*a*f)

theorem Leading.zero {a f : ℂ} (l : Leading w v N a f)
    (hv : PoleBound N) (hc : v.Small w.c) : 0 + 7*a*f = 0 := by
  rw [zero_add]
  apply l.diff.zero
  rw [w.apply]
  exact Place.scaled hv hc (by simpa using v.order.ge_pow hc.bounded 7) l.top.bounded

end

end QS.ParticularAlg.Fast.Branch
