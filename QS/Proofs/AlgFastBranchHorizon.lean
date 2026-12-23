module

public import QS.Proofs.AlgFastBranchSites
public import QS.Proofs.AlgFastBranchTransfer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The invariant ℓ section and the elementary differential identities
on the signed affine chart. The two polar accelerations are treated
separately. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} (u : Signed w)

theorem norm₀ : u.c₀ ^ 2 = u.ℓ * (u.y₀ * (1-u.t₀^2)) := by
  apply Subtype.ext
  change w.c^2 = w.ell * (w.Y*(1-u.t^2))
  rw [t,mul_pow,u.sign,show (1:Germ)- -1*w.v^2 = 1+w.v^2 by ring]
  change w.c^2 = w.ell*w.coef
  rw [← w.coefficient u.hp,Polar.ell]
  have hk := w.hk.ne_zero
  field_simp

theorem dell (hp : w.p ≠ 0) : w.D w.ell = 2*(w.x-1)*w.ell := by
  have hi : w.D w.k⁻¹ = (w.x-1)*w.k⁻¹ := by
    have hh := inv_mul_cancel₀ w.hk.ne_zero
    have hd := congrArg w.D hh
    rw [w.D.leibniz,smul_eq_mul,smul_eq_mul,w.apply w.k,w.dk,w.D.map_one_eq_zero] at hd
    apply mul_left_cancel₀ w.hk.ne_zero
    unfold Polar.x
    linear_combination hd - w.k*w.k⁻¹*w.cp hp
  rw [Polar.ell,pow_two,w.D.leibniz,smul_eq_mul,hi]
  ring

def xRate (n : u.horizon) :=
  u.x₀^2 + u.c₀^2*(-u.ℓ^2*n^2+n^2) -
    2*u.ℓ*n*(u.c₀*algebraMap ℂ _ u.j*u.t₀) - u.rate₀*u.x₀

theorem xRate_val (n : u.horizon) (hn : n.val = w.n) : (u.xRate n).val = w.D w.x := by
  simp only [xRate,rate₀,Subalgebra.coe_sub,Subalgebra.coe_add,Subalgebra.coe_mul,
    Subalgebra.coe_neg,Subalgebra.coe_pow,hn]
  change w.x^2 + w.c^2*(-w.ell^2*w.n^2+w.n^2) - 2*w.ell*w.n*(w.c*u.J*u.t) -
    (w.a-u.b*u.t)*w.x = _
  rw [u.rate,Polar.x,w.D.leibniz,smul_eq_mul,smul_eq_mul,w.dc u.hp,w.apply w.X,w.dx,Tilt.W]
  unfold Polar.ell t Polar.v
  linear_combination -2*w.k⁻¹^2*w.n*w.c^2*w.T*u.sign

structure Regular : Prop where
  n : w.n ∈ u.horizon
  a : w.D w.a ∈ u.horizon
  s : w.D u.s ∈ u.horizon

variable {u} (h : u.Regular)

namespace Regular

include h in
theorem closed : ∀ x ∈ u.horizon, w.D x ∈ u.horizon := by
  have hl : w.a-w.B*w.v ∈ u.horizon := by
    rw [← u.rate]
    exact u.rate₀.property
  apply closedOn w (show u.horizon = Algebra.adjoin ℂ u.basic from rfl)
  intro z hz
  simp only [basic,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [← u.xRate_val ⟨w.n,h.n⟩ rfl]; exact (u.xRate _).property
  · rw [u.dt]; exact (u.b₀*(u.t₀^2-1)).property
  · exact h.a
  · rw [u.db]; exact (u.s₀-u.rate₀*u.b₀).property
  · exact h.s
  · rw [w.dy u.hp]; exact (2*(1-u.x₀-u.a₀)*u.y₀).property
  · rw [w.dc u.hp]; exact mul_mem (neg_mem hl) u.c₀.property
  · rw [dell u.hp]; exact (2*(u.x₀-1)*u.ℓ).property

def δ := chartD w u.horizon h.closed

theorem val (a : u.horizon) : (h.δ a).val = w.D a.val := rfl
theorem dx : h.δ u.x₀ = u.xRate ⟨w.n,h.n⟩ := Subtype.ext (u.xRate_val _ rfl).symm
theorem dt : h.δ u.t₀ = u.b₀*(u.t₀^2-1) := Subtype.ext u.dt
theorem db : h.δ u.b₀ = u.s₀-u.rate₀*u.b₀ := Subtype.ext u.db
theorem dy : h.δ u.y₀ = 2*(1-u.x₀-u.a₀)*u.y₀ := Subtype.ext (w.dy u.hp)
theorem dc : h.δ u.c₀ = -u.rate₀*u.c₀ := by
  apply Subtype.ext
  change w.D w.c = -(w.a-u.b*u.t)*w.c
  rw [u.rate,w.dc u.hp]
theorem dl : h.δ u.ℓ = 2*(u.x₀-1)*u.ℓ := Subtype.ext (dell u.hp)

end Regular

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! The logarithmic rates at the five types of equilibria, and
the application of the saddle theorem to the signed surface. -/

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} {u : Signed w} {χ : u.horizon →ₐ[ℂ] ℂ}

namespace Site

theorem x (e : u.Site χ) : χ u.x₀ = 0 := by
  rcases e with e|e|e|e|e <;> exact e.x

theorem c (e : u.Site χ) : χ u.c₀ = 0 := by
  rcases e with e|e|e|e|e <;> exact e.c

theorem angular (e : u.Site χ) :
    χ u.b₀*(χ u.t₀^2-1) = 0 ∧ χ u.s₀-(χ u.a₀-χ u.b₀*χ u.t₀)*χ u.b₀ = 0 ∧
    2*(1-χ u.x₀-χ u.a₀)*χ u.y₀ = 0 := by
  rcases e with e|e|e|e|e <;> rw [e.x,e.t,e.a,e.b,e.s,e.y] <;> norm_num

theorem rise (e : u.Site χ) :
    χ u.a₀ = 0 ∨ ∃ γ : ℂ, 0 < γ.re ∧ χ u.b₀ = γ ∧ χ u.t₀ = 1 := by
  rcases e with e|e|e|e|e
  · exact .inl e.a
  · exact .inl e.a
  · exact .inr ⟨1,by norm_num,e.b,e.t⟩
  · exact .inr ⟨2,by norm_num,e.b,e.t⟩
  exact .inr ⟨3,by norm_num,e.b,e.t⟩

end Site

structure Equilibrium (h : u.Regular) (χ : u.horizon →ₐ[ℂ] ℂ) : Prop where
  site : u.Site χ
  a : χ (h.δ u.a₀) = 0
  s : χ (h.δ u.s₀) = 0

namespace Equilibrium

variable {h : u.Regular} (e : Equilibrium h χ)

include e in
theorem zero : ∀ z : u.horizon, χ (h.δ z) = 0 := by
  refine u.induct₀ (fun z => χ (h.δ z) = 0) ?_ ?_ ?_ ?_ ?_ e.a ?_ e.s ?_ ?_ ?_
  · intro x y hx hy; rw [map_add,map_add,hx,hy,add_zero]
  · intro x y hx hy
    rw [h.δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hx,hy,mul_zero,mul_zero,add_zero]
  · intro c; rw [h.δ.map_algebraMap,map_zero]
  · simp only [h.dx,xRate,sub_image,map_add,map_mul,map_pow,e.site.x,e.site.c]
    ring
  · rw [h.dt,map_mul,sub_image,map_pow,map_one]
    exact e.site.angular.1
  · rw [h.db,rate₀,sub_image,map_mul,sub_image,map_mul]
    exact e.site.angular.2.1
  · rw [h.dy,map_mul,map_mul,sub_image,sub_image,map_one,map_ofNat]
    exact e.site.angular.2.2
  · rw [h.dc,map_mul,e.site.c,mul_zero]
  · have hl : χ u.ℓ = 0 := by rcases e.site with g|g|g|g|g <;> exact g.ell
    rw [h.dl,map_mul,hl,mul_zero]

def fixed (e : Equilibrium h χ) (hs : OnSurface w) : Fixed u.horizon where
  m := RingHom.ker χ
  D := h.δ
  stable := fun z _ => e.zero z
  residue := fun z => ⟨χ z,by rw [RingHom.mem_ker,sub_image,χ.commutes]; exact sub_self _⟩
  finite := by
    let _ := u.finite
    have hr (z : u.horizon) : ∃ c : ℂ, z - algebraMap ℂ _ c ∈ RingHom.ker χ :=
      ⟨χ z,by rw [RingHom.mem_ker,sub_image,χ.commutes]; exact sub_self _⟩
    obtain ⟨C,hC⟩ := (u.two hs).bound _ hr
    exact fun n => (hC n).1

variable (hs : OnSurface w)

def fall : (e.fixed hs).Falling u.ℓ where
  nonzero := fun he => (ell_trans w).ne_zero (congrArg Subtype.val he)
  g := 2*(u.x₀-1)
  a := -2
  neg := by norm_num
  diff := h.dl
  value := by
    change χ (_ - _) = 0
    rw [sub_image,map_mul,sub_image,map_ofNat,map_one,e.site.x,χ.commutes]
    change 2*((0:ℂ)-1)- -2 = 0
    ring

theorem rise : Nonempty (e.fixed hs).Rising := by
  have hp : (e.fixed hs).m ≠ ⊤ := (RingHom.ker_isPrime χ).ne_top
  rcases e.site.rise with ha|⟨γ,hγ,hb,ht⟩
  · have hy : u.y₀ ≠ 0 :=
      fun he => div_ne_zero (pow_ne_zero 2 w.hk.ne_zero) w.hg (congrArg Subtype.val he)
    refine ⟨⟨hp,u.y₀,hy,2*(1-u.x₀-u.a₀),2,by norm_num,h.dy,?_⟩⟩
    change χ (_ - _) = 0
    rw [sub_image,map_mul,map_ofNat,sub_image,sub_image,map_one,e.site.x,ha,χ.commutes]
    change 2*((1:ℂ)-0-0)-2 = 0
    ring
  have hn : u.t₀-1 ≠ 0 := by
    intro he
    have he₀ : u.t₀ = 1 := by linear_combination he
    have he' : u.t = 1 := congrArg Subtype.val he₀
    have hf := u.norm
    rw [he',one_pow,sub_self,mul_zero,mul_zero] at hf
    exact zero_ne_one hf
  refine ⟨⟨hp,u.t₀-1,hn,u.b₀*(u.t₀+1),2*γ,?_,?_,?_⟩⟩
  · simpa using hγ
  · change h.δ (u.t₀-1) = _
    rw [sub_diff,h.δ.map_one_eq_zero,h.dt]
    ring
  change χ (_ - _) = 0
  rw [sub_image,map_mul,map_add,map_one,hb,ht,χ.commutes]
  change γ*(1+1)-2*γ = 0
  ring

theorem arc (hr : (e.fixed hs).IntegralRates) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), Nonempty (Fixed.Arc (e.fixed hs) K) := by
  let _ := u.finite
  let _ := Algebra.FiniteType.isNoetherianRing ℂ u.horizon
  obtain ⟨r⟩ := e.rise hs
  exact Fixed.saddle ((u.two hs).surface _) hr r (e.fall hs)

theorem sectionOf {K : Type} [Field K] [Algebra ℂ K] (g : Fixed.Arc (e.fixed hs) K) :
    Section h.δ (RingHom.ker g.φ) := by
  have hl := g.vanish (e.fall hs)
  refine ⟨RingHom.ker_isPrime _,?_,?_,hl⟩
  · intro a ha
    change g.φ a = 0 at ha
    change g.φ ((e.fixed hs).D a) = 0
    apply PowerSeries.ext
    intro n
    rw [g.deriv,ha,map_zero,mul_zero]
  change g.φ u.c₀ = 0
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← map_pow,u.norm₀,map_mul,hl,zero_mul]

end Equilibrium

end

end QS.ParticularAlg.Fast.Branch.Signed

/-! The boundary differential equation with a power of 1+t included to clear the signed jet
denominators. -/

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {w : Polar} (u : Signed w)

def factor (m : ℕ) := (1+u.t₀)^m * u.ℓ * u.y₀ * u.c₀^5
def multiplier (m : ℕ) := 7*u.a₀-5*u.b₀*u.t₀-m*u.b₀*(u.t₀-1)

private theorem power {A : Type} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) {a b : A} (h : D a = b*a) (m : ℕ) :
    D (a^m) = m*b*a^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,D.leibniz,smul_eq_mul,smul_eq_mul,ih,h,Nat.cast_succ]
    ring

variable {u}

theorem Regular.diff_factor (h : u.Regular) (m : ℕ) :
    h.δ (u.factor m) = -u.multiplier m * u.factor m := by
  have ht : h.δ (1+u.t₀) = (u.b₀*(u.t₀-1))*(1+u.t₀) := by
    rw [map_add,h.δ.map_one_eq_zero,h.dt]; ring
  unfold factor multiplier
  rw [h.δ.leibniz,h.δ.leibniz,h.δ.leibniz,power (A := u.horizon) h.δ ht m,power (A := u.horizon) h.δ h.dc 5,h.dl,h.dy]
  simp only [smul_eq_mul,rate₀,Nat.cast_ofNat]
  ring

/-- The polynomial lift has to agree with the original residual,
including all row subtractions. -/
def Lifted (u : Signed w) (N : Germ) (m : ℕ) (F : u.horizon) : Prop :=
  F.val = (u.factor m).val*N

def Equation (h : u.Regular) (P : Ideal u.horizon) (N : Germ) : Prop :=
  ∃ m : ℕ, ∃ F : u.horizon, u.Lifted N m F ∧ h.δ F + u.multiplier m * F ∈ P

theorem Section.equation {h : u.Regular} {P : Ideal u.horizon} {N : Germ}
    (s : Section h.δ P) (hv : PoleBound N) {m : ℕ} {F : u.horizon} (hl : u.Lifted N m F) :
    Equation h P N := by
  obtain ⟨K,hK,hA,v,hv'⟩ := Generic.exists_of_prime (A := u.horizon)
    (D := h.δ) (P := P) s.prime s.stable
  have he := transfer (A := u.horizon) hv h.δ u.c₀ (u.factor m) (u.multiplier m) F
    (fun a => w.apply a.val) (h.diff_factor m) hl v.σ ((hv' _).mpr s.c)
  refine ⟨m,F,hl,(hv' _).mp ?_⟩
  rw [map_add,map_mul]
  exact he

end

end QS.ParticularAlg.Fast.Branch.Signed
