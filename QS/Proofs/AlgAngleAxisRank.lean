module

public import QS.Lib.IndependentClockDimensionAngularRank
public import QS.Lib.IndependentClockDimensionFirstOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local rank at both fixed points of the angular conic. The ring of
bounded elements with bounded iterated derivatives is local. Reduce
by the *normal scale* r before looking at its ordinary residue. The
five triangular equations then give divisibility by r, including
information about the potentially nilpotent velocity b modulo r. -/

@[expose] public section

namespace QS.Conic20.Axis

open IndependentClock IndependentClock.Direction ActiveClock MomentField

noncomputable section

variable {R : Type*} [CommRing R] {F : Type*} [Field F] [CharZero F]
  {D : Derivation ℤ R R} {r μ t b A L C X N I : R}

/- A,L,C,X,E are the ratios of the radial variable, S+2b, the
conic equation, the scaled tilt and 1/p to their common scale r.
Set N = E n/k² and I = E I₂. Use the same triangular coordinates
as in IndependentClock.Direction.Normal.change. -/
def q (t b C X N I : R) := 4*C+8*(b+2*t)*I-2*X-30*t*N
def h (L N : R) := 4*L+20*N
def u (A X t N : R) := 4*A+X+2*t*N
def z (b X N : R) := 4*b*X-16*N
def m (b N : R) := 4*b*N

structure Divides (r t b A L C X N I : R) : Prop where
  dq : r ∣ q t b C X N I
  dh : r ∣ h L N
  du : r ∣ u A X t N
  dz : r ∣ z b X N
  dm : r ∣ m b N

/-- Apply the triangular pivots using the trivial order on the
residue field. Only the two coefficients t and b and their jets
are tested. The residue map need not preserve differentiation. -/
theorem rank (π : R →+* F) (hu : ∀ a, π a ≠ 0 → IsUnit a)
    (hb : π b = 0) (e : Normal D t b μ A L C X N I) :
    q t b C X N I = 0 ∧ h L N = 0 ∧ u A X t N = 0 ∧ z b X N = 0 ∧ m b N = 0 := by
  let o : F → ℚ := fun _ => 0
  have p : Boundary π o := ⟨⟨by intros; simp [o],by intros; simp [o]⟩,fun _ _ => rfl,hu⟩
  have hb' : Higher o (π b) 0 := .inl hb
  obtain ⟨T,hs,ht⟩ := p.sign e.conic hb'
  obtain ⟨ht',hb''⟩ := p.jets ht (AtPole.Near.small.mpr hb') e.dt e.db
  exact e.vanish_all (p.probe D) hs ht' hb''

theorem divisibility (π : R →+* F) (hu : ∀ a, π a ≠ 0 → IsUnit a)
    (hr : π r = 0) (hb : π b = 0)
    {δ : Derivation ℤ (Reduction r) (Reduction r)}
    (e : Normal δ (reduce r t) (reduce r b) (reduce r μ) (reduce r A)
      (reduce r L) (reduce r C) (reduce r X) (reduce r N) (reduce r I)) :
    Divides r t b A L C X N I := by
  have hk : ∀ a ∈ Ideal.span ({r} : Set R), π a = 0 := by
    intro a ha
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,hr,zero_mul]
  let f := Ideal.Quotient.lift _ π hk
  have hf : ∀ a, f a ≠ 0 → IsUnit a := by
    intro a ha
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (hu y ha).map (reduce r)
  obtain ⟨hq,hh,hU,hz,hm⟩ := rank f hf hb e
  constructor <;> apply (reduce_zero r _).mp <;>
    simp only [q,h,u,z,m,map_mul,map_add,map_sub,map_ofNat] at * <;> assumption

/-- At a differential prime over r,b the tilt ratio must be
nonzero. All the other normal ratios are now determined. -/
structure Limit (π : R →+* F) (r t b μ A L C X N I : R) : Prop where
  small : π r = 0
  stop : π b = 0
  sign : π t ^ 2 = 1
  rate : π μ = 0
  tilt : π X ≠ 0
  radial : π A = -π X/4
  ang : π L = 0
  conic : π C = π X/2
  nu : π N = 0
  pol : π I = 0

theorem values (π : R →+* F) (hr : π r = 0) (hb : π b = 0)
    (d : Divides r t b A L C X N I)
    (hi : π N = 0 → π I = 0)
    (hp : π A = 1 ∨ π L = 1 ∨ π C = 1 ∨ π X = 1 ∨ π N ≠ 0)
    (he : angle t b = r*C)
    (hμ : π X = -4 ∨ π X = 2 ∨ π X = 1 →
      π μ * π X = π t*π b*π X + 2*π t*π N) :
    Limit π r t b μ A L C X N I := by
  have hz {a} (ha : r ∣ a) : π a = 0 := by
    obtain ⟨v,rfl⟩ := ha
    rw [map_mul,hr,zero_mul]
  have hN := hz d.dz
  simp only [z,map_sub,map_mul,map_ofNat,hb,mul_zero,zero_mul,zero_sub,neg_eq_zero] at hN
  have hn := (mul_eq_zero.mp hN).resolve_left (by norm_num)
  have hj := hi hn
  have ha := hz d.du
  have hl := hz d.dh
  have hc := hz d.dq
  have ht := congrArg π he
  simp only [q,h,u,angle,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,hn,hj,hb,hr,
    zero_mul,mul_zero,zero_add,add_zero] at ha hl hc ht hμ
  have ha' : π A = -π X/4 := by linear_combination ha/4
  have hl' : π L = 0 := by linear_combination hl/4
  have hc' : π C = π X/2 := by linear_combination hc/4
  have hp' : π X = -4 ∨ π X = 2 ∨ π X = 1 := by
    rcases hp with h|h|h|h|h
    · exact .inl (by linear_combination 4*ha'-4*h)
    · exact (zero_ne_one (hl'.symm.trans h)).elim
    · exact .inr (.inl (by linear_combination 2*h-2*hc'))
    · exact .inr (.inr h)
    exact (h hn).elim
  have hx : π X ≠ 0 := by rcases hp' with h|h|h <;> rw [h] <;> norm_num
  exact ⟨hr,hb,by linear_combination ht/2,(mul_eq_zero.mp (hμ hp')).resolve_right hx,
    hx,ha',hl',hc',hn,hj⟩

end
end QS.Conic20.Axis

/-! The second angular comparison. After dividing the five triangular
coordinates by r, specialize at a differential prime over (r,b).
The inhomogeneous term in the angular equation forces a nonzero
constant derivative. The pressure row rules this out. -/

namespace QS.Conic20.Axis

open IndependentClock.Direction

noncomputable section

variable {F : Type*} [Field F] [CharZero F] {δ : Derivation ℤ F F}

/-- Repeat the triangular elimination one order further. The
undifferentiated pressure correction need only be constant. -/
theorem obstruction {T Y Q H U Z M f : F} (hs : T^2 = 1) (ht : δ T = 0)
    (hy : Y ≠ 0) (hy' : δ Y = 0) (hf : δ f = 0)
    (dq : 2*δ Q = 8*T*H+3*T*Z-27*M-5*Y)
    (dh : 2*δ H = Z+T*M-7*T*Y)
    (du : 2*δ U = 4*U+3*M)
    (dz : 2*δ Z = -4*Z+12*T*M)
    (dm : 2*δ M = -8*M)
    (e : 16*Q-64*T*H+32*U-68*M = f) : False := by
  have num (n : ℕ) [n.AtLeastTwo] : δ (OfNat.ofNat n) = 0 := δ.map_natCast n
  have e₁ : 128*T*H-16*T*Z+128*U+144*M+368*Y = 0 := by
    have d := congrArg δ e
    simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,num,ht,hf] at d
    linear_combination 2*d-16*dq+64*T*dh-32*du+68*dm+(64*M-448*Y)*hs
  have e₂ : 512*U+192*T*Z-832*M-896*Y = 0 := by
    have d := congrArg δ e₁
    simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,num,ht,hy',map_zero] at d
    linear_combination 2*d-128*T*dh+16*T*dz-128*du-144*dm+(64*M+896*Y)*hs
  have e₃ : -1536*T*Z+13824*M+3584*Y = 0 := by
    have d := congrArg δ e₂
    simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,num,ht,hy',map_zero] at d
    linear_combination 2*d-512*du-192*T*dz+832*dm-4*e₂-2304*M*hs
  have e₄ : -73728*M+14336*Y = 0 := by
    have d := congrArg δ e₃
    simp only [map_neg,map_add,Derivation.leibniz,smul_eq_mul,num,ht,hy',map_zero] at d
    linear_combination 2*d+1536*T*dz-13824*dm+4*e₃+18432*M*hs
  have d := congrArg δ e₄
  simp only [map_neg,map_add,Derivation.leibniz,smul_eq_mul,num,hy',map_zero] at d
  exact hy (by linear_combination e₄/14336 + (2*d+73728*dm)/114688)

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R} {π : R →+* F}
  {t b r μ A L C X N I : R}

/-- Before the second division, retain the residues of the errors
in the differential equations. In the scalar equation only the
derivative of the error residue is needed. -/
structure Comparison (D : Derivation ℤ R R) (π : R →+* F) (δ : Derivation ℤ F F)
    (r t b μ A L C X N I : R) : Prop where
  lim : Limit π r t b μ A L C X N I
  div : Divides r t b A L C X N I
  comm : ∀ a, δ (π a) = π (D a)
  reg : ∀ a b, r*a = r*b → a = b
  dr : D r = r*μ
  conic : angle t b = r*C
  dt : D t = (1+t^2)*b
  db : D b = (-2+t*b)*b+r*(L-A*b)
  dc : D C+μ*C = 2*t*b*C+2*(b+2*t)*(L-A*b)
  di : D I+μ*I = t*b*I-r*(A*I)
  da : ∃ v, 2*(D A+μ*A) = 2*(2+t*b)*A+X+(3*t+b)*N+r*v ∧
    π v = -6*π A^2+π A*π X
  dl : ∃ v, 2*(D L+μ*L) = 4*t*b*L+b*X+(26-10*t^2-9*t*b-4*b^2)*N+r*v ∧
    π v = -13*π t*π A*π X-5*π t*π X^2
  dx : ∃ v, D X+μ*X = t*b*X+2*t*N+r*v ∧ π v = -π A*π X+π X^2
  dn : ∃ v, D N+μ*N = (-2+t*b)*N+r*v ∧ π v = 0
  scalar : ∃ v, row t b A L C X N I+r*v = 0 ∧ δ (π v) = 0

namespace Comparison

variable (p : Comparison D π δ r t b μ A L C X N I)
include p

omit [CharZero F] in
theorem tilt : δ (π X) = 0 := by
  obtain ⟨v,hv,_⟩ := p.dx
  have e := congrArg π hv
  rw [p.comm]
  simpa only [map_add,map_mul,p.lim.rate,p.lim.nu,p.lim.stop,p.lim.small,
    zero_mul,mul_zero,add_zero] using e

omit [CharZero F] in
private theorem step {a y w : R} (ha : a = r*y) (hd : 2*(D a+μ*a) = r*w) :
    2*δ (π y) = π w := by
  rw [ha,D.leibniz,smul_eq_mul,smul_eq_mul,p.dr] at hd
  have hh : 2*(D y+2*μ*y) = w := p.reg _ _ (by linear_combination hd)
  rw [p.comm,← hh]
  simp only [map_mul,map_add,map_ofNat,p.lim.rate,mul_zero,zero_mul,add_zero]

variable {Q H U Z M : R}

theorem first (hq : q t b C X N I = r*Q) (hh : h L N = r*H)
    (hu : u A X t N = r*U) (hz : z b X N = r*Z) (hm : m b N = r*M) :
    2*δ (π Q) = 8*π t*π H+3*π t*π Z-27*π M-5*π X^2 := by
  obtain ⟨vx,dx,hx⟩ := p.dx
  obtain ⟨vn,dn,hn⟩ := p.dn
  have num (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := D.map_natCast n
  have he := p.step hq (w := 4*t*b*Q+4*(b+2*t)*H-4*(b+2*t)*b*U+
      (b+3*t)*Z+(2*(b+2*t)*t-31)*M+
      16*(L-A*b)*I-16*(b+2*t)*A*I-4*vx-60*t*vn) (by
    simp only [q,map_add,map_sub,D.leibniz,smul_eq_mul,num,p.dt,p.db]
    unfold q at hq
    unfold h at hh
    unfold u at hu
    unfold z at hz
    unfold m at hm
    linear_combination 8*p.dc+16*(b+2*t)*p.di-4*dx-60*t*dn+
      4*t*b*hq+4*(b+2*t)*hh-4*(b+2*t)*b*hu+(b+3*t)*hz+(2*(b+2*t)*t-31)*hm)
  rw [he]
  simp only [map_add,map_sub,map_mul,map_ofNat,p.lim.stop,p.lim.pol,hx,hn,p.lim.radial]
  linear_combination 4*π M*p.lim.sign

theorem second (hh : h L N = r*H) (hz : z b X N = r*Z) (hm : m b N = r*M) :
    2*δ (π H) = π Z+π t*π M-7*π t*π X^2 := by
  obtain ⟨vl,dl,hl⟩ := p.dl
  obtain ⟨vn,dn,hn⟩ := p.dn
  have num (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := D.map_natCast n
  have he := p.step hh (w := 4*t*b*H+Z+(t+b)*M+4*vl+40*vn-20*N*C) (by
    simp only [h,map_add,D.leibniz,smul_eq_mul,num]
    have hc := p.conic
    unfold angle at hc
    unfold h at hh
    unfold z at hz
    unfold m at hm
    linear_combination 4*dl+40*dn-20*N*hc+4*t*b*hh+hz+(t+b)*hm)
  rw [he]
  simp only [map_add,map_sub,map_mul,map_ofNat,p.lim.stop,p.lim.nu,hl,hn,p.lim.radial]
  ring

theorem third (hu : u A X t N = r*U) (hm : m b N = r*M) :
    2*δ (π U) = 4*π U+3*π M := by
  obtain ⟨va,da,ha⟩ := p.da
  obtain ⟨vx,dx,hx⟩ := p.dx
  obtain ⟨vn,dn,hn⟩ := p.dn
  have num (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := D.map_natCast n
  have he := p.step hu (w := (4+2*t*b)*U+(2+t^2)*M+4*va+2*vx+4*t*vn) (by
    simp only [u,map_add,D.leibniz,smul_eq_mul,num,p.dt]
    unfold u at hu
    unfold m at hm
    linear_combination 4*da+2*dx+4*t*dn+(4+2*t*b)*hu+(2+t^2)*hm)
  rw [he]
  simp only [map_add,map_mul,map_pow,map_ofNat,p.lim.stop,p.lim.sign,ha,hx,hn,p.lim.radial]
  ring

omit [CharZero F] in
theorem fourth (hz : z b X N = r*Z) (hm : m b N = r*M) :
    2*δ (π Z) = -4*π Z+12*π t*π M := by
  obtain ⟨vx,dx,_⟩ := p.dx
  obtain ⟨vn,dn,hn⟩ := p.dn
  have num (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := D.map_natCast n
  have he := p.step hz (w := (-4+4*t*b)*Z+12*t*M+8*b*vx+8*(L-A*b)*X-32*vn) (by
    simp only [z,map_sub,D.leibniz,smul_eq_mul,num,p.db]
    unfold z at hz
    unfold m at hm
    linear_combination 8*b*dx-32*dn+(-4+4*t*b)*hz+12*t*hm)
  rw [he]
  simp only [map_add,map_mul,map_sub,map_neg,map_ofNat,p.lim.stop,p.lim.ang,hn]
  ring

omit [CharZero F] in
theorem fifth (hm : m b N = r*M) : 2*δ (π M) = -8*π M := by
  obtain ⟨vn,dn,_⟩ := p.dn
  have num (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := D.map_natCast n
  have he := p.step hm (w := (-8+4*t*b)*M+8*b*vn+8*(L-A*b)*N) (by
    simp only [m,D.leibniz,smul_eq_mul,num,p.db]
    unfold m at hm
    linear_combination 8*b*dn+(-8+4*t*b)*hm)
  rw [he]
  simp [p.lim.stop,p.lim.nu,map_ofNat]

theorem exclude : False := by
  obtain ⟨Q,hq⟩ := p.div.dq
  obtain ⟨H,hh⟩ := p.div.dh
  obtain ⟨U,hu⟩ := p.div.du
  obtain ⟨Z,hz⟩ := p.div.dz
  obtain ⟨M,hm⟩ := p.div.dm
  obtain ⟨v,hv,hv'⟩ := p.scalar
  have eq : (16+4*t*b)*Q+(-64*t-20*b)*H+4*(22-14*t^2-40*t*b+b^2)*U+
      (-34-34*t^2-76*t*b-8*b^2)*M = -4*v+(12*X-56*t*N)*C := by
    apply p.reg
    have hc := p.conic
    unfold q at hq
    unfold h at hh
    unfold u at hu
    unfold m at hm
    unfold angle at hc
    unfold row at hv
    linear_combination 4*hv+(12*X-56*t*N)*hc-(16+4*t*b)*hq-(-64*t-20*b)*hh-
      4*(22-14*t^2-40*t*b+b^2)*hu-(-34-34*t^2-76*t*b-8*b^2)*hm
  have ht : δ (π t) = 0 := by rw [p.comm,p.dt,map_mul,p.lim.stop,mul_zero]
  have hx : δ (π X^2) = 0 := by rw [sq,δ.leibniz,p.tilt]; simp
  refine obstruction (f := -4*π v + 6*π X^2) p.lim.sign ht (pow_ne_zero 2 p.lim.tilt)
    hx ?_ (p.first hq hh hu hz hm) (p.second hh hz hm) (p.third hu hm)
    (p.fourth hz hm) (p.fifth hm) ?_
  · have num (n : ℕ) [n.AtLeastTwo] : δ (OfNat.ofNat n) = 0 := δ.map_natCast n
    simp only [map_add,δ.leibniz,smul_eq_mul,map_neg,num,hv',hx]; ring
  have he := congrArg π eq
  simp only [map_mul,map_add,map_neg,map_sub,map_pow,map_ofNat,p.lim.stop,p.lim.sign,
    p.lim.nu,p.lim.conic] at he
  linear_combination he

end Comparison
end
end QS.Conic20.Axis
