module

public import QS.Proofs.CoreZeroElimNatural
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! Reconstruction and the cleared scalar differential equation. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Module

/-! Linear combinations modulo jets through fourteen. All inverses are of coefficients proved nonzero along the core. -/

variable {b : Background} {a d : C} {f g h k : F}

def Cong (b : Background) (f g : F) := Low b (f-g)

namespace Cong

theorem refl (f) : Cong b f f := by rw [Cong,sub_self]; exact .zero

theorem of_same (e : Same b f g) : Cong b f g := by
  apply Order.zero.eq
  filter_upwards [e] with x hx z
  exact (sub_eq_zero.mpr (hx z)).symm

theorem symm (e : Cong b f g) : Cong b g f := by
  simpa only [Cong,neg_sub] using (Order.neg e)

theorem trans (e : Cong b f g) (p : Cong b g h) : Cong b f h := by
  simpa only [Cong,sub_add_sub_cancel] using Order.add e p

theorem eq (e : Cong b f g) (p : g = h) : Cong b f h := p ▸ e
theorem left (e : Cong b f g) (p : f = h) : Cong b h g := p ▸ e

theorem add (e : Cong b f g) (p : Cong b h k) : Cong b (f+h) (g+k) := by
  rw [Cong,add_sub_add_comm]
  exact Order.add e p

theorem sub (e : Cong b f g) (p : Cong b h k) : Cong b (f-h) (g-k) := by
  rw [Cong,sub_sub_sub_comm]
  exact Order.sub e p

theorem mul (e : Cong b f g) (s : Sm b a) : Cong b (fixed a*f) (fixed a*g) := by
  rw [Cong,← mul_sub]
  exact Order.mul e s

theorem cancel (s : Sm b a) (p : UnitAt b a) (e : Cong b (fixed a*f) (fixed a*g)) :
    Cong b f g := by
  have k (h : F) : Cong b (fixed a⁻¹*(fixed a*h)) h := by
    apply of_same
    filter_upwards [p.near s] with x hx z
    exact inv_mul_cancel_left₀ hx _
  exact (k _).symm.trans ((e.mul (s.inv p)).trans (k _))

end Cong

/-- A span is an additive family containing all lower rows and
closed under coefficients with controlled angular derivatives. -/
structure Closed (b : Background) (P : F → Prop) : Prop where
  low : ∀ {f : F}, Low b f → P f
  sub : ∀ {f g : F}, P f → P g → P (f-g)
  mul : ∀ {f : F} {a : C}, P f → Regular b a → P (fixed a*f)

def Extend (b : Background) (P : F → Prop) (t f : F) : Prop :=
  ∃ a, Regular b a ∧ P (f-fixed a*t)

abbrev Span (b : Background) := Extend b (Low b)

variable {P Q : F → Prop} {t : F}

theorem base (b : Background) : Closed b (Low b) :=
  ⟨fun h => h,fun h k => h.sub k,fun h s => h.mul s.sm⟩

namespace Closed

theorem zero (p : Closed b P) : P 0 := p.low .zero

theorem add (p : Closed b P) (h : P f) (k : P g) : P (f+g) := by
  simpa only [zero_sub,sub_neg_eq_add] using p.sub h (p.sub p.zero k)

theorem congr (p : Closed b P) (h : P f) (e : Cong b f g) : P g := by
  simpa only [sub_sub_cancel] using p.sub h (p.low e)

theorem cancel (p : Closed b P) (s : Regular b a) (u : UnitAt b a) (e : P (fixed a*f)) : P f := by
  apply p.congr (p.mul e (s.inv u)) (Cong.of_same _)
  filter_upwards [u.near s.sm] with x hx z
  exact inv_mul_cancel_left₀ hx _

theorem extend (p : Closed b P) (t : F) : Closed b (Extend b P t) := by
  constructor
  · intro f h
    refine ⟨0,Natural.zero,?_⟩
    rw [show fixed (0:C) = 0 from rfl,zero_mul,sub_zero]
    exact p.low h
  · rintro f g ⟨a,sa,ha⟩ ⟨c,sc,hc⟩
    refine ⟨_,sa.sub sc,?_⟩
    rw [show fixed (a-c) = fixed a-fixed c from rfl,sub_mul,sub_sub_sub_comm]
    exact p.sub ha hc
  · rintro f a ⟨c,sc,hc⟩ sa
    refine ⟨_,sa.mul sc,?_⟩
    rw [show fixed (a*c) = fixed a*fixed c from rfl,mul_assoc,← mul_sub]
    exact p.mul hc sa

theorem incl (_p : Closed b P) (t : F) (h : P f) : Extend b P t f := by
  refine ⟨0,Natural.zero,?_⟩
  rwa [show fixed (0:C) = 0 from rfl,zero_mul,sub_zero]

theorem generator (p : Closed b P) (t : F) : Extend b P t t := by
  refine ⟨1,Natural.one,?_⟩
  rw [show fixed (1:C) = 1 from rfl,one_mul,sub_self]
  exact p.zero

theorem use (p : Closed b P) (inc : ∀ {f : F}, Q f → P f) (v : P t)
    (e : Extend b Q t f) : P f := by
  obtain ⟨a,s,k⟩ := e
  simpa only [sub_add_cancel] using p.add (inc k) (p.mul v s)

/-- Substitute a feedback term whose multiplier is zero on the core. -/
theorem feedback (p : Closed b P) (s : Regular b a) (z : Vanishes b a)
    (e : P (f-fixed a*f)) : P f := by
  apply p.cancel (Natural.one.sub s) (fun x hx => by
    rw [Pi.sub_apply,Pi.one_apply,z x hx,sub_zero]; exact one_ne_zero)
  rwa [show fixed (1-a) = 1-fixed a from rfl,sub_mul,one_mul]

end Closed

end Module

section Three

/-! Eliminate three lower harmonic coefficients and clear the two final rows. The feedback determinant equals one wherever the shear vanishes. -/

variable {b : Background} {l : C} {χ u v y r t : F}

/-- The sixth row at degrees 15 and 16, and the seventh at index 15.
The amplitude itself is the free v slot at degree 16. The tests are
normalized by the same 16! at every degree. -/
structure First (b : Background) (l : C) (χ u v y : F) : Prop where
  first : Span b (fixed l*v) u
  next : Extend b (Span b u) (fixed l*y) v
  last : Extend b (Extend b (Span b (fixed l*χ)) v) u y

/-- The remaining two scalar equations. The two principal multipliers
are units. All other columns at degree ≤ 16 are still present. -/
structure Last (b : Background) (l : C) (χ u v y r t : F) (a h : C) : Prop where
  principal : Regular b a
  diag : Regular b h
  a_unit : UnitAt b a
  h_unit : UnitAt b h
  seventh : Extend b (Extend b (Span b u) v) y (fixed l*r - fixed a*χ)
  sixth : Extend b (Extend b (Extend b (Span b χ) u) v) y (fixed l*t - fixed h*r)

theorem First.solve (e : First b l χ u v y) (s : Regular b l) (z : Vanishes b l) :
    Span b (fixed l*χ) u ∧ Span b (fixed l*χ) v ∧ Span b (fixed l*χ) y := by
  let P := Span b (fixed l*χ)
  have p : Closed b P := (base b).extend _
  have q := p.extend v
  have u' : Extend b P v u := q.use (fun h => q.low h) (q.mul (p.generator _) s) e.first
  obtain ⟨c,hc,kc⟩ := q.use (fun h => h) u' e.last
  obtain ⟨a,ha,ka⟩ := e.first
  obtain ⟨d,hd,j,hj,k⟩ := e.next
  have i : P v := by
    have m := p.add (p.add (p.low k) (p.mul (p.low ka) hj)) (p.mul (p.mul kc s) hd)
    apply p.feedback (((hj.mul ha).add (hd.mul hc)).mul s) (fun x hx => by
      rw [Pi.mul_apply,z x hx,mul_zero])
    rw [show fixed ((j*a+d*c)*l) = (fixed j*fixed a+fixed d*fixed c)*fixed l from rfl]
    convert m using 1
    ring
  have f := p.use (fun h => p.low h) (p.mul i s) e.first
  exact ⟨f,i,p.use (fun h => p.use (fun h => h) i h) f e.last⟩

/-- Cleared equations on the two order-seventeen slots. -/
structure Links (b : Background) (l : C) (χ r t : F) (a h d : C) : Prop where
  u : Regular b a
  v : Regular b h
  lower : Regular b d
  first : UnitAt b a
  second : UnitAt b h
  u_row : Cong b (fixed l*r) (fixed a*χ)
  v_row : Cong b (fixed l*t) (fixed h*r+fixed d*χ)

theorem Last.solve {a h : C} (e : Last b l χ u v y r t a h) (s : Regular b l)
    (z : Vanishes b l) (i : First b l χ u v y) :
    ∃ a' d, Links b l χ r t a' h d := by
  obtain ⟨p,q,w⟩ := i.solve s z
  have A := (base b).extend (fixed l*χ)
  have B := (base b).extend χ
  have top {f} (k : Extend b (Extend b (Span b u) v) y f) : Span b (fixed l*χ) f :=
    A.use (fun g => A.use (fun g => A.use (fun g => A.low g) p g) q g) w k
  have sub {f} (k : Span b (fixed l*χ) f) : Span b χ f :=
    B.use (fun g => B.low g) (B.mul ((base b).generator _) s) k
  obtain ⟨c,hc,m⟩ := top e.seventh
  obtain ⟨d,hd,n⟩ := B.use (fun g => B.use (fun g =>
    B.use (fun g => g) (sub p) g) (sub q) g) (sub w) e.sixth
  refine ⟨_,_,e.principal.add (hc.mul s),e.diag,hd,?_,e.h_unit,?_,?_⟩
  · intro x hx
    simpa only [Pi.add_apply,Pi.mul_apply,z x hx,mul_zero,add_zero] using e.a_unit x hx
  · unfold Cong
    rw [show fixed (a+c*l) = fixed a + fixed c*fixed l from rfl,add_mul,mul_assoc (fixed c),
      ← sub_sub]
    exact m
  · unfold Cong
    rw [← sub_sub]
    exact n

end Three

section Gradient

/-! Eliminate the two degree-seventeen slots from the full differential. Only the error along the complex normal can enter without a shear factor. -/

variable {b : Background} {l a h d : C} {χ u v y r t : F} {e α Ω γ : Form}

def applyTo (Ω : Form) (X : VF) : C := fun x => Ω x (X x)

theorem Sm.applyTo {X : VF} (p : Sm b Ω) (q : Sm b X) : Sm b (applyTo Ω X) :=
  (p.and q).mono fun _ i => i.1.clm_apply i.2

def Weighted (Ω : Form) (f : F) (X : VF) := fixed (applyTo Ω X)*f

/-- Differential in the moving plane. α is the negative dual of B.
All slots have been divided by the same 16!, including r and t. -/
structure Gradient (b : Background) (l : C) (e α : Form) (χ u v y r t : F) where
  g₁ : Form
  g₂ : Form
  g₃ : Form
  g₄ : Form
  g₅ : Form
  h₁ : Equivariant b g₁
  h₂ : Equivariant b g₂
  h₃ : Equivariant b g₃
  h₄ : Equivariant b g₄
  h₅ : Equivariant b g₅
  row : ∀ {X}, Sm b X → Cong b (act X χ)
    (Weighted e t X + Weighted α r X + Weighted g₁ (fixed l*r) X +
     Weighted g₂ χ X + Weighted g₃ u X + Weighted g₄ v X + Weighted g₅ y X)

def GradientRow (b : Background) (e α γ : Form) (χ r t : F) :=
  ∀ {X}, Sm b X → Cong b (act X χ)
    (Weighted e t X + Weighted α r X + Weighted γ χ X)

theorem Gradient.reduce (q : Gradient b l e α χ u v y r t)
    (i : First b l χ u v y) (p : Links b l χ r t a h d)
    (s : Regular b l) (z : Vanishes b l) :
    ∃ γ, Equivariant b γ ∧ GradientRow b e α γ χ r t := by
  obtain ⟨f,g,k⟩ := i.solve s z
  have B := (base b).extend χ
  have sub {f} (m : Span b (fixed l*χ) f) : Span b χ f :=
    B.use (fun w => B.low w) (B.mul ((base b).generator _) s) m
  obtain ⟨c,hc,ic⟩ := sub f
  obtain ⟨o,ho,io⟩ := sub g
  obtain ⟨m,hm,im⟩ := sub k
  refine ⟨_,((((q.h₁.times p.u).add q.h₂).add (q.h₃.times hc)).add
    (q.h₄.times ho)).add (q.h₅.times hm),?_⟩
  intro X sx
  have U : Cong b u (fixed c*χ) := ic
  have V : Cong b v (fixed o*χ) := io
  have Y : Cong b y (fixed m*χ) := im
  have w := (((((Cong.refl (b := b) (Weighted e t X + Weighted α r X)).add
    (p.u_row.mul (q.h₁.sm.applyTo sx))).add (Cong.refl (Weighted q.g₂ χ X))).add
    (U.mul (q.h₃.sm.applyTo sx))).add (V.mul (q.h₄.sm.applyTo sx))).add (Y.mul (q.h₅.sm.applyTo sx))
  apply (q.row sx).trans (w.eq _)
  funext z x
  simp only [Weighted,fixed,applyTo,times,Pi.add_apply,Pi.mul_apply,add_apply,smul_apply,smul_eq_mul]
  ring

def leading (l a h d : C) := h*a+l*d
def drift (l a : C) (α γ : Form) := times a α + times l γ
def omegaForm (l a h d : C) (e α γ : Form) :=
  times (leading l a h d) e + times l (drift l a α γ)

/-- S is defined by the cleared identity, so its differentiated estimates
must apply to the actual residual, with the fit fixed at z. -/
def remainder (l : C) (χ : F) (Ω : Form) : Forms :=
  fun z x => (l x*l x) • fderiv ℝ (χ z) x - (χ z x) • Ω x

theorem remainder_sm (p : Sm b l) (q : Smooth b χ) (s : Sm b Ω) :
    FormsSm b (remainder l χ Ω) := by
  filter_upwards [p,q,s] with x hx qx sx z
  exact ((hx.mul hx).smul ((qx z).fderiv_right (m := ∞) (by simp))).sub ((qx z).smul sx)

theorem Links.omega (p : Links b l χ r t a h d) (s : Regular b l)
    (E : Equivariant b e) (A : Equivariant b α) (G : Equivariant b γ) :
    Equivariant b (omegaForm l a h d e α γ) :=
  (E.times ((p.v.mul p.u).add (s.mul p.lower))).add
    (((A.times p.u).add (G.times s)).times s)

theorem Links.factor (p : Links b l χ r t a h d) (s : Sm b l)
    (E : Sm b e) (A : Sm b α) (g : GradientRow b e α γ χ r t) {X} (sx : Sm b X) :
    ∃ f k, Low b f ∧ Low b k ∧
      slot (remainder l χ (omegaForm l a h d e α γ)) X =
        fixed (applyTo e X)*f + fixed l*k := by
  have u : Low b (fixed l*r-fixed a*χ) := p.u_row
  have v : Low b (fixed l*t-(fixed h*r+fixed d*χ)) := p.v_row
  have w := ((v.mul (E.applyTo sx)).add (u.mul (A.applyTo sx))).add
    (Order.mul (g sx) s)
  refine ⟨_,_,u.mul p.v.sm,w,?_⟩
  funext z x
  simp only [slot,remainder,omegaForm,drift,leading,times,Weighted,act,D,fixed,applyTo,
    Pi.sub_apply,Pi.mul_apply,Pi.add_apply,sub_apply,add_apply,smul_apply,smul_eq_mul]
  ring

theorem Links.discard (p : Links b l χ r t a h d) (s : Regular b l) (q : Smooth b χ)
    (E : Equivariant b e) (A : Equivariant b α) (G : Equivariant b γ)
    (g : GradientRow b e α γ χ r t) (small : Small b l) (k : Small b (applyTo e b.K)) :
    Discard b (remainder l χ (omegaForm l a h d e α γ)) := by
  refine ⟨remainder_sm s.sm q (p.omega s E A G).sm,?_,?_⟩
  · intro X sx
    obtain ⟨f,v,hf,hv,eq⟩ := p.factor s.sm E.sm A.sm g sx
    rw [eq]
    exact (hf.mul (E.sm.applyTo sx)).add (hv.mul s.sm)
  obtain ⟨f,v,hf,hv,eq⟩ := p.factor s.sm E.sm A.sm g (smoothK b)
  rw [eq]
  exact (k.discount hf).add (small.discount hv)

end Gradient

section Assemble

/-! Use one open tube for the identities, the differentiated estimates and all choices of the fixed
rotation. -/

def spinP (b : Background) (e : Form) (P Q : C) (x : E3) :=
  e x (b.K x) = P x * ↑(fderiv ℝ b.Ψ x (normal b.B x)) +
    Q x * ↑(fderiv ℝ b.Ψ x (binormal b.B x))

structure Geometry (b : Background) (e α : Form) : Prop where
  n : Sm b (normal b.B)
  l : Sm b (binormal b.B)
  shearNat : Regular b (shear b.B)
  shearSm : Small b (shear b.B)
  zero : Vanishes b (shear b.B)
  normal : Equivariant b e
  dual : Equivariant b α
  dual_unit : UnitAt b (applyTo α b.K)
  angle : Small b (applyTo e b.K)
  spin : ∃ P Q, Sm b P ∧ Sm b Q ∧ ∀ᶠ x in 𝓝ˢ b.Γ, spinP b e P Q x
  testN : ∀ᶠ x in 𝓝ˢ b.Γ, e x (CoreZero.normal b.B x) = 1
  testL : ∀ᶠ x in 𝓝ˢ b.Γ, e x (binormal b.B x) = Complex.I

variable {b : Background} {W : Set E3} {a h d : C} {u v y r t : F} {e α γ : Form}

def data (b : Background) (a h d : C) (e α γ : Form) : Coeff where
  Ω := omegaForm (shear b.B) a h d e α γ
  A := applyTo (drift (shear b.B) a α γ) b.K
  S := remainder (shear b.B) b.amplitude (omegaForm (shear b.B) a h d e α γ)

def offset (b : Background) (a : C) (α γ : Form) : C :=
  applyTo (drift (shear b.B) a α γ) (binormal b.B) -
    (fun _ => Complex.I) * applyTo (drift (shear b.B) a α γ) (normal b.B)

theorem equation (s : Sm b (shear b.B)) (q : Smooth b b.amplitude) (Ω : Form)
    (o : Sm b Ω) :
    ∀ᶠ x in 𝓝ˢ b.Γ, ∀ z, AmplitudeAt (shear b.B) (b.amplitude z)
      Ω (remainder (shear b.B) b.amplitude Ω z) x := by
  filter_upwards [s,q,o,remainder_sm s q o] with x sx qx ox hx z
  refine ⟨sx,qx z,ox,hx z,Eventually.of_forall fun y v => ?_⟩
  simp only [remainder,sub_apply,smul_apply,smul_eq_mul]
  ring

theorem Geometry.assemble (g : Geometry b e α) (hw : b.Ready W) (tr : Transport b)
    (q : Smooth b b.amplitude) (p : Links b (shear b.B) b.amplitude r t a h d)
    (m : Equivariant b γ) (j : GradientRow b e α γ b.amplitude r t) :
    ∃ V, V ⊆ W ∧ IsOpen V ∧ b.Γ ⊆ V ∧ ∃ w, b.Elimination V w := by
  let Ω := omegaForm (shear b.B) a h d e α γ
  let w := data b a h d e α γ
  let f := leading (shear b.B) a h d
  have s := g.shearNat
  have B := (p.v.mul p.u).add (s.mul p.lower)
  have β := ((g.dual.times p.u).add (m.times s)).sm
  have O : Equivariant b Ω := p.omega s g.normal g.dual m
  have eq := equation s.sm q Ω O.sm
  have rem := p.discard s q g.normal g.dual m j g.shearSm g.angle
  obtain ⟨M,mp,bound⟩ := O.bounds g.l
  obtain ⟨D,dp,R⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (rem.bounds tr g.n g.l w rfl)).exists
  obtain ⟨P,Q,sp,sq,k⟩ := g.spin
  have mask : ∀ᶠ x in 𝓝ˢ b.Γ, x ∈ W := hw.open_fit.mem_nhdsSet.mpr hw.around
  have all := mask.and (eq.and ((β.applyTo (smoothK b)).and
    ((B.sm.mul sp).and ((B.sm.mul sq).and (k.and
    (g.testN.and (g.testL.and (bound.and R))))))))
  obtain ⟨V,op,inc,sub⟩ := mem_nhdsSet_iff_exists.mp all
  refine ⟨V,fun _ hx => (sub hx).1,op,inc,w,?_⟩
  refine ⟨fun z _ _ hx => (sub hx).2.1 z,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨fun _ hx => (sub hx).2.2.1.contDiffWithinAt,f*P,f*Q,
      fun _ hx => (sub hx).2.2.2.1.contDiffWithinAt,
      fun _ hx => (sub hx).2.2.2.2.1.contDiffWithinAt,?_⟩
    intro x hx
    have h := (sub hx).2.2.2.2.2.1
    unfold spinP at h
    simp only [CoreZero.spin,w,data,omegaForm,times,applyTo,f,Pi.add_apply,Pi.mul_apply,
      add_apply,smul_apply,smul_eq_mul,h]
    ring
  · intro x hx
    simp only [w,data,applyTo,drift,times,Pi.add_apply,add_apply,smul_apply,smul_eq_mul,
      g.zero x hx,zero_mul,add_zero]
    exact mul_ne_zero (p.first x hx) (g.dual_unit x hx)
  · intro x hx
    simp only [w,data,omegaForm,times,leading,Pi.add_apply,Pi.mul_apply,add_apply,
      smul_apply,smul_eq_mul,g.zero x hx,zero_mul,add_zero,core g.testN hx,mul_one]
    exact mul_ne_zero (p.second x hx) (p.first x hx)
  · have o : Sm b (offset b a α γ) :=
      (β.applyTo g.l).sub ((Sm.cnst _).mul (β.applyTo g.n))
    refine ⟨_,fun _ hx => (core o hx).continuousAt,?_⟩
    intro x hx
    have h := (sub hx).2.2.2.2.2.2
    simp only [w,data,offset,applyTo,omegaForm,times,Pi.sub_apply,Pi.mul_apply,
      Pi.add_apply,add_apply,smul_apply,smul_eq_mul,h.1,h.2.1]
    ring
  · exact ⟨M,mp,fun z _ _ hx => (sub hx).2.2.2.2.2.2.2.2.1 z⟩
  exact ⟨D,dp.le,fun z _ _ hx => (sub hx).2.2.2.2.2.2.2.2.2 z⟩

theorem Geometry.finish (g : Geometry b e α) (hw : b.Ready W) (tr : Transport b)
    (q : Smooth b b.amplitude) (i : First b (shear b.B) b.amplitude u v y)
    (j : Last b (shear b.B) b.amplitude u v y r t a h)
    (k : Gradient b (shear b.B) e α b.amplitude u v y r t) :
    ∃ V, V ⊆ W ∧ IsOpen V ∧ b.Γ ⊆ V ∧ ∃ w, b.Elimination V w := by
  obtain ⟨a',d,p⟩ := j.solve g.shearNat g.zero i
  obtain ⟨γ,m,r⟩ := k.reduce i p g.shearNat g.zero
  exact g.assemble hw tr q p m r

end Assemble

end
end QS.CoreZero.Elim
