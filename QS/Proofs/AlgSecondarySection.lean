module

public import QS.Proofs.AlgStarPath
public import QS.Proofs.AlgFastBranchThird
public import QS.Proofs.TransverseCenterMiddleHigh
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The eight generators on the signed horizon of `ParticularAlgebraicity` carry the same section as
in `TransverseKernelRigidity`. Only the two profile combinations in Q, C and M
have to be matched. In particular we need no statement about N at
the middle site or at zero tilt on the right. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open StarSeries QS.RankTransverse.V.Fast

noncomputable section

variable {w : Polar} (u : Signed w)

/-- The angular coordinates of `TransverseKernelRigidity` in the horizon algebra of
`ParticularAlgebraicity`. -/
def angleChart : Angle.Chart u.horizon where
  x := u.x₀
  t := u.t₀
  a := u.a₀
  b := u.b₀
  s := u.s₀
  y := u.y₀
  c := u.c₀
  l := u.ℓ
  gen := by
    let B := Algebra.adjoin ℂ ({u.x₀,u.t₀,u.a₀,u.b₀,u.s₀,u.y₀,u.c₀,u.ℓ} : Set u.horizon)
    have h : B.map u.horizon.val = u.horizon := by
      unfold B
      rw [AlgHom.map_adjoin]
      simp only [Set.image_insert_eq,Set.image_singleton]
      rfl
    apply top_unique
    intro x _
    have hx : x.val ∈ B.map u.horizon.val := by rw [h]; exact x.2
    obtain ⟨y,hy,he⟩ := hx
    exact (show y = x from Subtype.ext he) ▸ hy

variable {u} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  {K : Type} [Field K] [Algebra ℂ K] {N : Germ}

theorem Side.angular {γ : ℂ} (g : u.Side χ γ) : u.angleChart.Side χ γ :=
  ⟨g.x,g.t,g.a,g.b,g.s,g.y,g.c,g.ell⟩

theorem Regular.angular_remainder (f : u.Regular) :
    u.angleChart.remainder f.δ = f.remainder := by
  simp only [Angle.Chart.remainder,Angle.Chart.H,Angle.Chart.N,Angle.Chart.R,Angle.Chart.O,
    Angle.Chart.rate,angleChart,Regular.remainder,Regular.H,Regular.N,Regular.R,Regular.O,rate₀]

-- Unfold the three factors once before comparing the two definitions on the horizon.
set_option maxHeartbeats 650000 in
theorem angular_third_eq (u : Signed w) : u.angleChart.pressure = u.third := by
  simp only [Angle.Chart.pressure,Angle.Chart.factorA,Angle.Chart.factorS,Angle.Chart.factorQ,
    Angle.Chart.errA,Angle.Chart.errS,Angle.Chart.errQ,angleChart,third,radialFactor,
    spinFactor,quadFactor,radialError,spinError,quadError]

theorem Regular.angular_third (f : u.Regular) (q : Third f) : u.angleChart.Third f.δ := by
  rw [Angle.Chart.Third,angular_third_eq]
  exact q

def Path.trace (p : Path f χ N K) : Angle.Chart.Trace u.angleChart f.δ χ K :=
  ⟨p.φ,p.deriv,p.value,p.moves,p.curve.c,p.curve.ell⟩

namespace SecondaryRows

def e (v : ℕ → ℂ) := 2-profileD v
def k (v : ℕ → ℂ) :=
  (13*profileD v^2-53*profileD v+58-16*profileH v)/48

theorem profile (v : ℕ → ℂ) : 2-e v = profileD v := by rw [e,sub_sub_cancel]

/-- The extra term in the quartic is exactly the xY term of the
mixed pressure row. The coefficient of c² can be set to zero here. -/
theorem correction_eq (f : u.Regular) (v : ℕ → ℂ) :
    u.x₀*product f v = 4*Angle.Signed.correction u.angleChart f.δ
      (algebraMap ℂ _ (e v)) (algebraMap ℂ _ (k v)) (algebraMap ℂ _ 0) := by
  let ι := algebraMap ℂ u.horizon
  have he : ι (profileD v) = 2-ι (e v) := by
    rw [← profile v,show ι (2-e v) = ι 2-ι (e v) from map_sub ι 2 (e v),map_ofNat]
  have hk : 16*ι (profileH v) =
      13*ι (profileD v)^2-53*ι (profileD v)+58-48*ι (k v) := by
    have q : 16*profileH v = 13*profileD v^2-53*profileD v+58-48*k v := by
      unfold k
      ring
    simpa only [map_mul,map_add,map_sub,map_pow,map_ofNat] using congrArg ι q
  rw [product,transverse_identity _ _ _ _ _ _ _ _ _ _ _ he hk]
  simp only [Angle.Signed.correction,Angle.M.shift,Angle.Chart.H,Angle.Chart.N,
    Angle.Chart.rate,angleChart,map_zero,ι]
  ring

end SecondaryRows

section Specialization

open SecondaryRows

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ} (f : u.Regular)

theorem Regular.angular_rows :
    u.angleChart.Boundary (8*f.δ u.a₀ +
      qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ (u.d₀ (constants d s))) ∧
    u.angleChart.Boundary (24*f.δ u.s₀ +
      sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ (u.d₀ (constants d s)) (f.δ u.a₀)) := by
  obtain ⟨hq,hc⟩ := lift_rows h.regular h.center h.particular h.rows
  exact ⟨Vanish.get (u.q_zero f.n _ hq),Vanish.get (u.s_zero f.n _ hc rfl)⟩

theorem Regular.angular_rules : u.angleChart.Rules f.δ := by
  refine ⟨⟨f.dt,f.db,f.dy⟩,?_,f.dc,f.dl,?_,u.d₀ (constants d s),f.angular_rows⟩
  · let n : u.horizon := ⟨(polar h).n,f.n⟩
    refine ⟨u.c₀*(-u.ℓ^2*n^2+n^2),-2*n*(u.c₀*algebraMap ℂ _ u.j*u.t₀),?_⟩
    change f.δ u.x₀-(u.x₀-u.rate₀)*u.x₀ = _
    rw [f.dx,xRate]
    simp only [angleChart,n]
    ring
  change u.c₀^2 = u.ℓ*u.y₀*(1-u.t₀^2)
  rw [u.norm₀,mul_assoc]

variable {f} (p : Path f χ (residual d s) K)

theorem Path.angular_pressure (W : u.horizon) (hW : W.val = (polar h).W (constants d s)) :
    p.φ (u.angleChart.polynomial f.δ (e (constants d s)) (k (constants d s)) 0) = -p.φ W := by
  have hn : (polar h).n*algebraMap ℂ Germ (constants d s 3) = 1 := by
    change algebraMap ℂ Germ (d.profiles.n : ℂ)*algebraMap ℂ Germ ((d.profiles.n⁻¹ : ℝ) : ℂ) = 1
    rw [← map_mul,← Complex.ofReal_mul,mul_inv_cancel₀ h.regular.transverse,
      Complex.ofReal_one,map_one]
  have ha : constants d s 19 = 0 :=
    Complex.ofReal_eq_zero.mpr (h.particular 1 1 (by decide)
      (by exact ⟨by decide,by decide,rfl⟩) s h.center).1
  obtain ⟨i,j,hij⟩ := mixed_remainder f _ hn ha (m_row h) W hW
  rw [mul_right_comm u.x₀ u.y₀,correction_eq,map_zero] at hij
  have hc : p.φ u.c₀ = 0 := p.curve.c
  have hl : p.φ u.ℓ = 0 := p.curve.ell
  have eq := congrArg p.φ hij
  simp only [map_add,map_mul,map_ofNat,hc,hl,zero_mul,add_zero] at eq
  rw [Angle.Chart.polynomial,f.angular_remainder,map_add,map_mul]
  rw [show u.angleChart.y = u.y₀ from rfl]
  apply mul_left_cancel₀ (Path.pos (K := K) 4 (by decide))
  push_cast
  linear_combination eq

theorem Path.angular_section :
    p.trace.Section (e (constants d s)) (k (constants d s)) 0 := by
  refine ⟨f.angular_rules,?_,?_,?_⟩
  · rw [SecondaryRows.profile]
    exact f.angular_rows.1
  · rw [SecondaryRows.profile]
    exact f.angular_rows.2
  obtain ⟨W,l,hW,hd⟩ := pole_exists f _ (m_row h)
  let Z := u.angleChart.polynomial f.δ (e (constants d s)) (k (constants d s)) 0
  have hz : p.φ Z = -p.φ W := p.angular_pressure W hW
  have he : p.φ (f.δ (Z+W)) = 0 :=
    p.trace.stable (Z+W) (by change p.φ _ = _; rw [map_add,hz,neg_add_cancel])
  have hc : p.φ u.c₀ = 0 := p.curve.c
  rw [map_add,map_add,hd,map_add,map_mul,map_mul,hc,zero_mul,add_zero] at he
  change p.φ (f.δ Z) = p.φ (4-2*u.a₀-4*u.rate₀-u.x₀)*p.φ Z
  rw [hz,mul_neg]
  exact eq_neg_of_add_eq_zero_left he

end Specialization
end
end QS.ParticularAlg.Fast.Branch.Signed

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

open StarSeries QS.RankTransverse.V.Fast

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {d : PressureData} {J : Set ℝ} {s : ℝ}
  {h : Chart d J s} {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ}
  {f : u.Regular} (p : Path f χ (residual d s) K)

/-- On either side, the norm has nonzero constant term. If tilt and
angle both vary, the identity for cW forces the scalar multiplier
of W to vanish already in the original field. -/
theorem side_pole {γ : ℂ} (g : u.Side χ γ) (hx : p.φ u.x₀ ≠ 0)
    {n : ℕ} (hn : 0 < n) (ht : p.coeff n u.t₀ ≠ 0)
    (W : u.horizon) (hW : W.val = (polar h).W (constants d s)) : W = 0 := by
  have hy : p.φ u.y₀ ≠ 0 := by
    intro hz
    have e := p.trace.eval (z := u.y₀) hz
    rw [g.y] at e
    norm_num at e
  have hu : 1-p.φ u.t₀^2 ≠ 0 := by
    intro hz
    apply ht
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp hz).symm with a|a <;>
      simp [coeff,a,PowerSeries.coeff_one,hn.ne']
  have hc : p.φ u.c₀ = 0 := p.curve.c
  have eq := congrArg p.φ (cW (u := u) _ W hW)
  simp only [map_mul,sub_image,map_one,map_pow,p.φ.commutes,hc,zero_mul] at eq
  have t := (mul_eq_zero.mp eq.symm).resolve_right hu
  have b := (mul_eq_zero.mp t).resolve_right (pow_ne_zero _ hy)
  have a := (mul_eq_zero.mp b).resolve_right (pow_ne_zero _ hx)
  have hz := (map_eq_zero_iff _ (algebraMap ℂ (PowerSeries K)).injective).mp a
  apply Subtype.ext
  rw [hW,Polar.W,Polar.coeff_const,hz,map_zero,zero_mul,zero_mul,zero_mul,zero_mul]
  rfl

include p in
/-- At the middle site the fourth slot forces angular motion. The
sixth and seventh pressure slots of `TransverseKernelRigidity` then contradict one another. -/
theorem middle_impossible (g : u.Side χ 2) : False := by
  have hx := p.trace.middle_moving f.angular_rules (f.angular_third (third_row f)) g.angular
  have q := p.angular_section
  have h₀ : p.φ u.x₀ ≠ 0 := p.nonzero (a := u.x₀) (n := 1) hx
  obtain ⟨W,_,hW,_⟩ := pole_exists f _ (m_row h)
  have hw := p.side_pole g h₀ (by decide : 0 < 4) (q.moving g.angular hx) W hW
  apply q.exclude_middle g.angular hx
  exact (p.angular_pressure W hW).trans (by rw [hw,map_zero,neg_zero])

theorem right_cubic (g : u.Side χ 3) (hx : p.coeff 2 u.x₀ = 0) : p.coeff 2 u.y₀^3 = 0 := by
  have hz := p.at_rate p.dx (i := 2) (by
    rw [rate₀,sub_image,sub_image,map_mul,g.x,g.a,g.b,g.t]
    norm_num) hx
  have r : p.trace.Right := ⟨g.angular,f.angular_rules,hz,f.angular_third (third_row f)⟩
  exact r.cubic

end
end QS.ParticularAlg.Fast.Branch.Signed.Path
