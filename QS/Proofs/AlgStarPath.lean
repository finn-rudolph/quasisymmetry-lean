module

public import QS.Proofs.AlgStarImage
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Specialization of the signed equations of `ParticularAlgebraicity`. The profile
parameter in both acceleration equations is the same constant.
The jets, field and M law apply at the secondary sites too. The
N law also applies when the displayed unit and reduction hold. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

open StarSeries NRow

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {d : PressureData} {J : Set ℝ}
    {s : ℝ} {h : Chart d J s} {u : Signed (polar h)}
    {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular} (p : Path f χ (residual d s) K)

theorem section_center (g : u.Star χ) : p.sectionInput.Center := by
  have h₀ (z : u.horizon) : PowerSeries.coeff 0 (p.φ z) = algebraMap ℂ K (χ z) := p.value z
  constructor <;> simp only [sectionInput,h₀,g.x,g.t,g.a,g.b,g.s,g.y,
    map_zero,map_ofNat,map_one,map_neg]

/-- Keep the scalar d in place when differentiating Q, so the final
argument of Identities is zero. -/
theorem section_jets :
    Identities (p.φ u.x₀) (p.φ u.t₀) (p.φ u.a₀) (p.φ u.b₀) (p.φ u.s₀) (p.φ u.y₀)
      (PowerSeries.C p.sectionInput.d) (p.φ (f.δ u.a₀)) (p.φ (f.δ (f.δ u.a₀)))
      (p.φ (f.δ u.s₀)) 0 := by
  obtain ⟨hq,hc⟩ := lift_rows h.regular h.center h.particular h.rows
  let D := u.d₀ (constants d s)
  obtain ⟨i,j,ha⟩ := Vanish.get (z := 8*f.δ u.a₀ + qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ D)
    (u.q_zero f.n (constants d s) hq)
  obtain ⟨k,l,hs⟩ := Vanish.get (z :=
    24*f.δ u.s₀+sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ D (f.δ u.a₀))
    (u.s_zero f.n (constants d s) hc (a' := f.δ u.a₀) rfl)
  have he : p.φ D = PowerSeries.C p.sectionInput.d := by
    rw [show D = algebraMap ℂ _ (profileD (constants d s)) from rfl,
      p.φ.commutes,PowerSeries.algebraMap_apply]
    rfl
  have hd : f.δ D = 0 := f.δ.map_algebraMap _
  have h₀ : p.φ u.c₀ = 0 := p.curve.c
  have hl : p.φ u.ℓ = 0 := p.curve.ell
  rw [← he]
  constructor
  · simpa only [qForm,map_add,sub_image,map_mul,map_pow,map_one,map_ofNat,h₀,hl,
      zero_mul,add_zero] using congrArg p.φ ha
  · simpa only [sForm,map_add,sub_image,neg_image,map_mul,map_pow,map_one,map_ofNat,h₀,hl,
      zero_mul,add_zero] using congrArg p.φ hs
  have e := congrArg p.φ (congrArg f.δ ha)
  simp only [qForm,pow_two,sub_diff,map_add,f.δ.leibniz,smul_eq_mul,hd,
    show f.δ 2 = 0 from f.δ.map_natCast 2,show f.δ 4 = 0 from f.δ.map_natCast 4,
    show f.δ 6 = 0 from f.δ.map_natCast 6,show f.δ 8 = 0 from f.δ.map_natCast 8,
    show f.δ 16 = 0 from f.δ.map_natCast 16,f.δ.map_one_eq_zero,f.dc,f.dl,f.dy,f.dt,f.db,
    sub_image,neg_image,map_mul,map_ofNat,map_one,map_zero,p.dx,h₀,hl] at e
  simp only [rate₀,sub_image,map_mul] at e
  unfold dQ
  linear_combination e

theorem section_flow : p.sectionInput.Flow := by
  obtain ⟨ha,hs,_⟩ := p.section_jets
  rw [p.euler_image] at ha
  rw [p.euler_image,p.euler_image] at hs
  refine ⟨?_,?_,ha,?_,hs,?_⟩ <;> simp only [sectionInput,Input.L,← p.euler_image,
    p.dx,f.dt,f.db,f.dy,rate₀,sub_image,map_mul,map_one,map_ofNat,map_pow]

/-- The factor 3 is the ratio of normalizations between R and 4M. -/
theorem section_pressure (W : u.horizon) (hW : W.val = (polar h).W (constants d s)) :
    4*p.φ W+3*p.sectionInput.M = 0 := by
  have hn : (polar h).n*algebraMap ℂ Germ (constants d s 3) = 1 := by
    change algebraMap ℂ Germ (d.profiles.n : ℂ)*algebraMap ℂ Germ ((d.profiles.n⁻¹ : ℝ) : ℂ) = 1
    rw [← map_mul,← Complex.ofReal_mul,mul_inv_cancel₀ h.regular.transverse,
      Complex.ofReal_one,map_one]
  have ha : constants d s 19 = 0 :=
    Complex.ofReal_eq_zero.mpr (h.particular 1 1 (by decide)
      (by exact ⟨by decide,by decide,rfl⟩) s h.center).1
  obtain ⟨i,j,hij⟩ := mixed_remainder f _ hn ha (m_row h) W hW
  have hc : p.φ u.c₀ = 0 := p.curve.c
  have hl : p.φ u.ℓ = 0 := p.curve.ell
  have e := congrArg p.φ hij
  simp only [map_add,map_mul,map_ofNat,hc,hl,zero_mul,add_zero,map_remainder] at e
  have he := pressure_identity p.section_jets (PowerSeries.C p.sectionInput.h)
  have hh : p.φ (product f (constants d s)) =
      correction (p.φ u.x₀) (p.φ u.t₀) (p.φ u.a₀) (p.φ u.b₀) (p.φ u.s₀) (p.φ u.y₀)
        (PowerSeries.C p.sectionInput.d) (PowerSeries.C p.sectionInput.h)
        (p.φ (f.δ u.a₀)) := by
    simp only [product,correction,sectionInput,map_add,sub_image,neg_image,map_mul,map_pow,
      map_one,map_ofNat,p.φ.commutes,PowerSeries.algebraMap_apply]
  rw [hh,add_assoc,he] at e
  exact e

omit [Algebra ℂ K] in
theorem euler_scale (r : K) (z : PowerSeries K) :
    euler (PowerSeries.C r*z) = PowerSeries.C r*euler z := by
  apply PowerSeries.ext
  intro n
  rw [euler,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul,euler,PowerSeries.coeff_mk]
  ring

theorem section_m :
    euler p.sectionInput.M =
      (4-p.sectionInput.x-2*p.sectionInput.a-4*p.sectionInput.L)*p.sectionInput.M := by
  obtain ⟨W,l,hW,hd⟩ := pole_exists f _ (m_row h)
  have e := p.section_pressure W hW
  have eq : PowerSeries.C (3:K)*p.sectionInput.M = PowerSeries.C (-4:K)*p.φ W := by
    rw [map_ofNat,map_neg,map_ofNat]
    linear_combination e
  have he := congrArg euler eq
  have hc : p.φ u.c₀ = 0 := p.curve.c
  rw [euler_scale,euler_scale,← p.euler_image,hd,map_ofNat,map_neg,map_ofNat,
    map_add,map_mul,map_mul,hc,zero_mul,add_zero] at he
  simp only [sub_image,map_mul,map_ofNat,rate₀] at he
  apply mul_left_cancel₀ (pos (K := K) 3 (by decide))
  push_cast
  let r := 4-p.φ u.x₀-2*p.φ u.a₀-4*(p.φ u.a₀-p.φ u.b₀*p.φ u.t₀)
  change 3*euler p.sectionInput.M = 3*(r*p.sectionInput.M)
  unfold r
  linear_combination he - (4-p.φ u.x₀-2*p.φ u.a₀-4*(p.φ u.a₀-p.φ u.b₀*p.φ u.t₀))*e

theorem section_n (ht : 1+χ u.t₀ ≠ 0)
    (hn : ∃ c : K, c ≠ 0 ∧ p.nSeries = PowerSeries.C c * p.sectionInput.residual) :
    euler p.sectionInput.residual =
      (5*p.sectionInput.b*p.sectionInput.t-7*p.sectionInput.a)*p.sectionInput.residual := by
  obtain ⟨c,hc,hn⟩ := hn
  have he := p.n_equation ht
  rw [hn,euler_scale] at he
  apply mul_left_cancel₀ ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hc)
  change _ = _*((5*p.φ u.b₀*p.φ u.t₀-7*p.φ u.a₀)*p.sectionInput.residual)
  linear_combination he

/-- At nonzero X, Y, V the identity for cW kills its scalar
coefficient in ℂ, hence the pole element in the original field. -/
theorem section_pole (hx : p.sectionInput.slots.x ≠ 0) (hy : p.sectionInput.slots.y ≠ 0)
    (hv : p.sectionInput.slots.v ≠ 0) : p.sectionInput.M = 0 := by
  obtain ⟨W,l,hW,_⟩ := pole_exists f _ (m_row h)
  have e := congrArg p.φ (cW (u := u) _ W hW)
  have hc : p.φ u.c₀ = 0 := p.curve.c
  rw [map_mul,map_mul,map_mul,map_mul,hc,zero_mul,sub_image,map_one,
    map_pow,map_pow,map_pow,p.φ.commutes] at e
  have nx : p.φ u.x₀ ≠ 0 := fun h => hx (by
    change PowerSeries.coeff 2 (p.φ u.x₀) = 0
    rw [h,map_zero])
  have ny : p.φ u.y₀ ≠ 0 := fun h => hy (by
    change PowerSeries.coeff 2 (p.φ u.y₀) = 0
    rw [h,map_zero])
  have nt : 1-p.φ u.t₀^2 ≠ 0 := by
    intro ht
    have hh := sq_eq_one_iff.mp (sub_eq_zero.mp ht).symm
    apply hv
    change PowerSeries.coeff 4 (p.φ u.t₀) = 0
    rcases hh with hh|hh <;> simp [hh,PowerSeries.coeff_one]
  have hσ := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right nt)
    ).resolve_right (pow_ne_zero _ ny))).resolve_right (pow_ne_zero _ nx)
  have hz := (map_eq_zero_iff _ (algebraMap ℂ (PowerSeries K)).injective).mp hσ
  have hw : W = 0 := by
    apply Subtype.ext
    rw [hW,Polar.W,Polar.coeff_const,hz,map_zero,zero_mul,zero_mul,zero_mul,zero_mul]
    rfl
  have hm := p.section_pressure W hW
  rw [hw,map_zero,mul_zero,zero_add] at hm
  apply (mul_eq_zero.mp hm).resolve_left
  exact pos 3 (by decide)

theorem section_laws (g : u.Star χ)
    (hn : ∃ c : K, c ≠ 0 ∧ p.nSeries = PowerSeries.C c * p.sectionInput.residual) :
    p.sectionInput.Laws :=
  ⟨p.section_m,p.section_n (by rw [g.t]; norm_num) hn,p.section_pole⟩

end

end QS.ParticularAlg.Fast.Branch.Signed.Path
