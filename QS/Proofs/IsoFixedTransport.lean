module

public import QS.Proofs.IsoFixedPivot
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Rotational phases cancel in products with the conjugate mode. At the
join the real growth term in Pu is 2 T log b. Divide by b² before taking
products. The limiting squared moduli of u/b² and h are stationary along
the meridional direction T. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

open Filter Topology
open High (terms Inv)
open scoped ContDiff ComplexConjugate

variable {b : Scale .nonzero} {x : E3} {g j : E3 → ℝ}

noncomputable def weight (b : Scale .nonzero) (z : E3) := (b.f.b z * b.f.b z)⁻¹
noncomputable def us (b : Scale .nonzero) (z : E3) := b.weight z * b.f.u b.v z
noncomputable def ws (b : Scale .nonzero) (z : E3) := b.weight z * b.weighted_deriv z

theorem weight_inv (b : Scale .nonzero) : Inv b.f b.U b.weight :=
  ⟨(b.reg.smooth_b.mul b.reg.smooth_b).inv (fun _ hz =>
    mul_ne_zero (b.reg.b_pos hz).ne' (b.reg.b_pos hz).ne'),
    fun _ hz φ => by rw [weight, b.reg.inv_b hz]; rfl⟩

theorem weight_ne (hx : x ∈ b.U) : b.weight x ≠ 0 :=
  inv_ne_zero (mul_ne_zero (b.reg.b_pos hx).ne' (b.reg.b_pos hx).ne')

theorem weight_slope (hx : x ∈ b.U) :
    along b.f.T b.weight x = -(2 * b.f.g x * b.weight x) := by
  have hc : ∀ z ∈ b.U, b.weight z * (b.f.b z * b.f.b z) = 1 :=
    fun z hz => inv_mul_cancel₀ (mul_ne_zero (b.reg.b_pos hz).ne' (b.reg.b_pos hz).ne')
  have he := diff_congr (b := b) b.f.T (g := fun z => b.weight z * (b.f.b z * b.f.b z))
    (j := fun _ => 1) hc hx
  rw [diff_mul _ hx (b.reg.smooth_b.mul b.reg.smooth_b) b.weight_inv.smooth,
    diff_mul _ hx b.reg.smooth_b b.reg.smooth_b,
    show along b.f.T (fun _ => 1) x = 0 by simp [along],
    show along b.f.T b.f.b x = b.f.g x * b.f.b x from
      (div_mul_cancel₀ _ (b.reg.b_pos hx).ne').symm] at he
  apply mul_right_cancel₀ (mul_ne_zero (b.reg.b_pos hx).ne' (b.reg.b_pos hx).ne')
  linear_combination he

theorem Pweight (hx : x ∈ b.U) (hg : ContDiffOn ℝ ∞ g b.U) :
    along b.f.P (fun z => b.weight z * g z) x =
      b.weight x * (along b.f.P g x - 2 * b.f.g x * g x) := by
  rw [Pmul hx hg b.weight_inv, weight_slope hx]
  ring

theorem us_smooth (b : Scale .nonzero) : ContDiffOn ℝ ∞ b.us b.U :=
  b.weight_inv.smooth.mul b.data.unknowns.u.smooth

theorem ws_control (b : Scale .nonzero) : Controlled b.U b.D b.F 1 b.ws :=
  b.data.unknowns.weighted.mul_left b.data.slabs b.weight_inv.smooth

noncomputable def product (b : Scale .nonzero) (g j : E3 → ℝ) (ε : ℝ) (z : E3) :=
  b.m g ε z * conj (b.m j ε z)

theorem product_smooth (b : Scale .nonzero) (hg : ContDiffOn ℝ ∞ g b.U) (hj : ContDiffOn ℝ ∞ j b.U)
    (ε : ℝ) : ContDiffOn ℝ ∞ (b.product g j ε) b.U :=
  (b.smooth_m hg ε).mul (Complex.conjCLE.contDiff.comp_contDiffOn (b.smooth_m hj ε))

private theorem product_dir (W : E3 → E3) (hx : x ∈ b.U) (hw : IsEquivariantAlong b.f.o b.f.e W x)
    (hg : ContDiffOn ℝ ∞ g b.U) (hj : ContDiffOn ℝ ∞ j b.U) (ε : ℝ) :
    dir W (b.product g j ε) x =
      b.m (along W g) ε x * conj (b.m j ε x) + b.m g ε x * conj (b.m (along W j) ε x) := by
  have hg' := (b.reg.diff (b.smooth_m hg ε) hx).hasFDerivAt
  have hj' := (b.reg.diff (b.smooth_m hj ε) hx).hasFDerivAt
  have conj_eq (u : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) u = conj u := rfl
  have h := hg'.mul (Complex.conjCLE.hasFDerivAt.comp x hj')
  unfold product dir
  rw [show (fun z => b.m g ε z * conj (b.m j ε z)) = b.m g ε * (Complex.conjCLE ∘ b.m j ε)
      from rfl, h.fderiv]
  have eg : dir W (b.m g ε) x = b.m (along W g) ε x := coeff_dir b.reg hg hx hw
  have ej : dir W (b.m j ε) x = b.m (along W j) ε x := coeff_dir b.reg hj hx hw
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    conj_eq, Complex.conjCLE_apply, smul_eq_mul, ← eg, ← ej, dir]
  ring

theorem product_T (hx : x ∈ b.U) (hg : ContDiffOn ℝ ∞ g b.U) (hj : ContDiffOn ℝ ∞ j b.U)
    (ε : ℝ) :
    dir b.f.T (b.product g j ε) x =
      b.m (along b.f.P g) ε x * conj (b.m j ε x) +
        b.m g ε x * conj (b.m (along b.f.P j) ε x) := by
  have hR : dir b.f.R (b.product g j ε) x = 0 := by
    rw [product_dir _ hx (b.f.equiv_R x) hg hj]
    unfold m
    rw [coeff_R b.reg hg hx b.hn, coeff_R b.reg hj hx b.hn]
    simp only [freq, map_mul, Complex.conj_I, map_intCast]
    ring
  rw [← product_dir _ hx (b.reg.equiv_P hx) hg hj]
  unfold dir at hR ⊢
  rw [P, map_add, map_smul, hR, smul_zero, add_zero]

namespace Pick

variable (p : b.Pick)

theorem us : p.Seen b.us (↑(b.weight p.point) * p.uv) := p.u.mul b.weight_inv

theorem Pus : p.Seen (along b.f.P b.us) 0 := by
  have hs := p.Pu.sub (p.u.mul (High.Inv.two.mul b.g_inv))
  refine (hs.mul b.weight_inv).congr (fun _ hx => (Pweight hx p.u.smooth).symm) ?_
  simp only [terms, Pi.mul_apply, Pi.ofNat_apply, p.slope]
  push_cast
  ring

theorem Pws (hu : p.uv = 0) : p.Seen (along b.f.P b.ws)
    (↑(b.weight p.point) * (↑(b.f.A p.point) *
      ((↑((terms b.f).B p.point) * freq b.n + ↑((terms b.f).py p.point)) *
        ↑((terms b.f).δ p.point) * p.hv))) :=
  ((p.Pw hu).mul b.weight_inv).congr
    (fun _ hx => (Pweight hx (g := b.weighted_deriv) b.data.unknowns.weighted.smooth).symm) rfl

variable {p} {a : ℂ}

theorem Seen.square (h : p.Seen g a) : Tendsto (fun ε => b.product g g ε (p.x ε)) b.filt
    (𝓝 (a * conj a)) :=
  h.lim.mul ((Complex.conjCLE.continuous.tendsto _).comp h.lim)

theorem Seen.stationary (h : p.Seen g a) (hp : p.Seen (along b.f.P g) 0) :
    Tendsto (fun ε => dir b.f.T (b.product g g ε) (p.x ε)) b.filt (𝓝 0) := by
  have ht := (hp.lim.mul ((Complex.conjCLE.continuous.tendsto _).comp h.lim)).add
    (h.lim.mul ((Complex.conjCLE.continuous.tendsto _).comp hp.lim))
  rw [zero_mul, map_zero, mul_zero, add_zero] at ht
  exact ht.congr' (p.loc.mono fun ε hx => (product_T hx h.smooth h.smooth ε).symm)

end Pick
end QS.Meridian.Fixed.Scale
