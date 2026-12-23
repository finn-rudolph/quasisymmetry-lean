module

public import QS.Proofs.ZeroJoinHighRatio
public import QS.Proofs.IsoTestLemma2
public import QS.Proofs.IsoTestTower
public import QS.Proofs.IsodynamicJoinLayer
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The slow test `obs` of `IsodynamicJoinTests` at any pairing.

* The instance `View.layer` of `Layer₀` at the flux order `j`, with
  `Z = Z_j`, `Y = p ∘ X^j`, `F = Y H / p J`, `W = (p b)²`.
* `obstruction₀` gives the Wronskian of `E F` in the clock `E = W · dot`; the common
  `Clock.wronskian` and `Clock.affine` give `dot F = 0`, so `F` is a constant `r`. The
  identity for `F` turns `F = r` into the law `T (X^j Λ) = 2 r b² J / ρ` on the join, which
  `Join.lemma2` excludes.
* The conclusion is given by `slow_of_order` and `Join.obs_visible_of_order`. -/

@[expose] public section

namespace QS.Meridian.High

variable {A₀ : ℝ}

open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- The order hypotheses of the slow test (no hypothesis on the pairing is needed). -/
structure Join.Order (b : Join A₀) (j : ℕ) : Prop where
  pos : 0 < j
  lower : ∀ i < j, ∃ r : ℝ, ∀ y ∈ b.S, (along b.f.X)^[i] (Join.Lam b) y = r
  exact : ¬ ∃ r : ℝ, ∀ y ∈ b.S, (along b.f.X)^[j] (Join.Lam b) y = r

namespace Join.Order

variable {b : Join A₀} {j : ℕ} (o : b.Order j)
include o

theorem iso : ∀ y ∈ b.S, Lam b y = Classical.choose (o.lower 0 o.pos) :=
  Classical.choose_spec (o.lower 0 o.pos)

end Join.Order

namespace Point

variable (b : Point A₀)

def lam := b.ofFun (Join.inv_Lam (b := b.join)).smooth
theorem rlam : b.Rel b.lam (Join.Lam b.join) := b.rel _

/-- The function `ρ / (2 b²)`, a trace. -/
abbrev cfun : E3 → ℝ := b.f.ρ * ((fun _ => (2:ℝ)) * (b.f.b * b.f.b))⁻¹

theorem trace_cfun : b.join.Trace b.cfun :=
  b.join.trace_rho.mul (((Join.Trace.const 2).mul (b.join.trace_b.mul b.join.trace_b)).inv
    fun _ hx => by
      have := (b.reg.b_pos hx).ne'
      simp only [Pi.mul_apply]
      positivity)

def cH := b.ofFun b.trace_cfun.smooth
theorem rcH : b.Rel b.cH b.cfun := b.rel _

/-- In the jet ring we have `H = ρ / (2 b²) · T Λ`. -/
theorem H_eq_c : b.data.H = b.cH * b.T b.lam := by
  refine b.pair.H.same (b.rcH.mul b.rlam.T) fun y hy => ?_
  have hb := (b.reg.b_pos hy).ne'
  simp only [terms, Pi.mul_apply, Pi.sub_apply, Pi.inv_apply]
  rw [Join.T_Lam (b := b.join) hy]
  field_simp

variable {b}

theorem Rel.Xn {a : b.Q} {u : E3 → ℝ} (ha : b.Rel a u) (n : ℕ) :
    b.Rel ((⇑b.X)^[n] a) ((along b.f.X)^[n] u) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.X

namespace View

variable {K : Type} [Field K] (v : b.View K)

theorem on_const {a : b.Q} {u : E3 → ℝ} (ha : b.Rel a u) {r : ℝ}
    (he : ∀ y ∈ b.join.S, u y = r) : v.p a = v.num r := by
  have h := v.on_zero (ha.sub (b.rc r))
    (fun y hy => by simp [he y hy])
  rwa [v.p.map_sub, sub_eq_zero] at h

variable {j : ℕ} (o : b.join.Order j)

/-- The lower flux coefficients of `Λ` are constants. -/
theorem lower (o : b.join.Order j) : ∀ i < j, v.T (v.p ((⇑b.X)^[i] b.lam)) = 0 := by
  intro i hi
  obtain ⟨r, hr⟩ := o.lower i hi
  rw [v.on_const (b.rlam.Xn i) hr, v.Tnum]

/-- The observation `H` vanishes on the join, so `p H = 0`. -/
theorem pH (o : b.join.Order j) : v.p b.data.H = 0 :=
  v.on_zero b.pair.H fun _ hy => Join.H_zero o.iso hy

theorem g_eq (o : b.join.Order j) : v.p b.g = v.p b.eta * v.p b.t := by
  have h := v.pH o
  rw [b.H_eq, v.p.map_mul, v.p.map_sub, v.p.map_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left v.rho_ne)

/-- The squared speed satisfies `p pu · W = T W`, `W = (p b)²`. -/
theorem pu_W (o : b.join.Order j) :
    v.p b.data.pu * v.p b.speed ^ 2 = v.T (v.p b.speed ^ 2) := by
  rw [sq, v.prod, v.map, b.Tb, b.pu_eq, v.p.map_mul, v.p.map_mul, v.p.map_mul, v.g_eq o]
  simp only [map_ofNat]
  ring

theorem order_T (a : b.Q) (n : ℕ) (h : ∀ i < n, v.T (v.p ((⇑b.X)^[i] a)) = 0) :
    QS.IsoJoin.Zp v.p b.X n (b.T a) ∧
      v.p ((⇑b.X)^[n] (b.T a)) = v.T (v.p ((⇑b.X)^[n] a)) :=
  QS.IsoJoin.smooth b.prodX b.T v.T _ (fun a => b.comm a) (fun a => v.map a) n a h

/-- The clock of the layer. -/
abbrev E (y : K) : K := v.p b.speed ^ 2 * v.dot y

theorem E_prod (y z : K) : v.E (y*z) = v.E y * z + y * v.E z := by
  simp only [E, v.dprod]; ring

/-- The rescaled layer at flux order `j`. -/
def layer [CharZero K] (o : b.join.Order j) : QS.IsoJoin.Layer₀ b.Q K where
  g := b.data.block b.T
  J := b.data.J
  H := b.data.H
  T := b.T
  p := v.p
  D := v.dot
  Z := QS.IsoJoin.Zideal (p := v.p) (X := b.X) b.prodX j
  Y := ⟨⟨fun a => v.p ((⇑b.X)^[j] a), by
      change v.p ((⇑b.X)^[j] 0) = 0
      rw [iterate_map_zero, v.p.map_zero]⟩, fun a c => by
      change v.p ((⇑b.X)^[j] (a + c)) = v.p ((⇑b.X)^[j] a) + v.p ((⇑b.X)^[j] c)
      rw [iterate_map_add, v.p.map_add]⟩
  F := v.p ((⇑b.X)^[j] b.data.H) / v.p b.data.J
  W := v.p b.speed ^ 2
  prod := v.dprod
  ker := fun a ha => (QS.IsoJoin.Zp_iff j a).mp ha 0 o.pos
  smooth := fun a ha => (v.order_T a j fun i hi => by
    rw [(QS.IsoJoin.Zp_iff j a).mp ha i hi, map_zero]).1
  coeff := fun a c hc => QS.IsoJoin.coeff b.prodX j a hc
  minor := fun _ ha _ hc _ hd _ he h => QS.IsoJoin.minor b.prodX j ha hc hd he h
  dp := v.dp
  dy := fun a ha => by
    have hs := v.order_T a j fun i hi => by rw [(QS.IsoJoin.Zp_iff j a).mp ha i hi, map_zero]
    change v.p ((⇑b.X)^[j] ((b.data.block b.T).d * b.T a)) =
      v.p (b.data.block b.T).i * v.dot (v.p ((⇑b.X)^[j] a))
    rw [QS.IsoJoin.coeff b.prodX j _ hs.1, hs.2, v.scale_d]
  pa := by
    have ha : v.p (b.data.block b.T).a = v.p (b.data.block b.T).t := by
      simp only [Data.block, Data.dd, Data.du, v.p.map_add, v.p.map_mul, v.p.map_neg, v.pH o,
        mul_zero, zero_add]
    rw [ha]
    change v.p (b.data.pu * b.data.Δ) * _ = v.p (b.data.I * b.data.Δ) * v.dot _
    rw [v.p.map_mul, v.p.map_mul, dot_eq, mul_right_comm, v.pu_W o]
    have := v.inv
    unfold View.I at this
    linear_combination (-(v.p b.data.Δ * v.T (v.p b.speed ^ 2))) * this
  pt := by
    change v.p (b.data.pu * b.data.Δ) * _ = v.p (b.data.I * b.data.Δ) * v.dot _
    rw [v.p.map_mul, v.p.map_mul, dot_eq, mul_right_comm, v.pu_W o]
    have := v.inv
    unfold View.I at this
    linear_combination (-(v.p b.data.Δ * v.T (v.p b.speed ^ 2))) * this
  hW := pow_ne_zero 2 v.speed_ne
  zH := by
    change QS.IsoJoin.Zp v.p b.X j b.data.H
    rw [b.H_eq_c]
    exact QS.IsoJoin.Zp_mul b.prodX _ (v.order_T b.lam j (v.lower o)).1
  yH := (div_mul_cancel₀ _ v.J_ne).symm

/-! ### The clock `E = W · dot` -/

variable {x : K}

section Clock

variable {v}

theorem Ratio.E (hx : v.Ratio x) : v.Ratio (v.E x) :=
  (Analytic.ratio ⟨_, by rw [sq]; exact v.speed.mul v.speed⟩).mul hx.dot

/-- No ratio can satisfy `E x = 1`. -/
theorem Ratio.E_no_one (hx : v.Ratio x) : v.E x ≠ 1 := by
  intro he
  have hd : v.dot x = (v.p b.speed * v.p b.speed)⁻¹ := by
    rw [← sq]
    exact eq_inv_of_mul_eq_one_right he
  refine hx.no_pos (a := (b.f.b * b.f.b)⁻¹) ?_ fun y hy => by
    have := b.reg.b_pos (b.join.inside hy)
    simp only [Pi.inv_apply, Pi.mul_apply]
    positivity
  rw [hd]
  exact v.inverse_track (v.speed.mul v.speed) (mul_ne_zero v.speed_ne v.speed_ne)
    fun y hy => by
      have := (b.reg.b_pos hy).ne'
      simp only [Pi.mul_apply]
      positivity

/-- The rescaled clock obeys the same periodicity obstruction as dot. -/
theorem E_clock (v : b.View K) : v.Clock v.E where
  prod := v.E_prod
  neg_two := by
    change v.p b.speed ^ 2 * v.dot (-2) = 0
    rw [map_neg, v.d_two, neg_zero, mul_zero]
  closed := fun hx => hx.E
  no_one := fun hx => hx.E_no_one

end Clock

/-- The flux coefficient of `H`: `Y H = p (ρ / 2b²) · T λ`, `λ = p (X^j Λ)`. -/
theorem yH_eq (o : b.join.Order j) :
    v.p ((⇑b.X)^[j] b.data.H) = v.p b.cH * v.T (v.p ((⇑b.X)^[j] b.lam)) := by
  have hs := v.order_T b.lam j (v.lower o)
  rw [b.H_eq_c, QS.IsoJoin.coeff b.prodX j _ hs.1, hs.2]

/-- The tracked value `λ` of the `j`-th flux derivative of `Λ`. -/
theorem track_lam (j : ℕ) :
    v.Track (v.p ((⇑b.X)^[j] b.lam)) ((along b.f.X)^[j] (Join.Lam b.join)) :=
  v.track (b.rlam.Xn j) (Join.tower b.join j)

theorem ratio_F (o : b.join.Order j) :
    v.Ratio (v.p ((⇑b.X)^[j] b.data.H) / v.p b.data.J) := by
  rw [v.yH_eq o]
  exact Ratio.frac ⟨_, (v.track b.rcH b.trace_cfun).mul (v.track_lam j).T⟩
    ⟨_, v.track b.pair.J (Join.trace_J b.join)⟩ v.J_ne

include v in
/-- The slow test is not flat at a point of the join. -/
theorem exclude_of_order [CharZero K] (o : b.join.Order j) : b.data.obs b.T ≠ 0 := by
  intro hz
  have hw := (v.layer o).obstruction₀ (v.i_ne_of_gamma (Join.gamma_zero_of_constant o.iso)) v.J_ne hz
  have hF := v.ratio_F o
  change 3 * (v.E (v.E _))^2 - 2 * v.E _ * v.E (v.E (v.E _)) = 0 at hw
  have h1 := v.E_clock.wronskian hF.E hw
  have h2 := v.E_clock.affine hF h1
  have h3 : v.dot (v.p ((⇑b.X)^[j] b.data.H) / v.p b.data.J) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 v.speed_ne)
  obtain ⟨r, hr⟩ := hF.constant h3
  -- the law on the join
  have hK : v.p b.cH * v.T (v.p ((⇑b.X)^[j] b.lam)) = v.num r * v.p b.data.J := by
    rw [← v.yH_eq o, ← hr, div_mul_cancel₀ _ v.J_ne]
  have heq := ((v.track b.rcH b.trace_cfun).mul (v.track_lam j).T).equal
    ((Track.num r).mul (v.track b.pair.J (Join.trace_J b.join))) hK
  apply o.exact
  refine Join.lemma2 o.pos o.lower (r := r) (fun y hy => ?_) b.mem
  have h := heq hy
  have hb := (b.reg.b_pos (b.join.inside hy)).ne'
  have hρ := (b.reg.rho_pos (b.join.inside hy)).ne'
  simp only [Pi.mul_apply, Pi.inv_apply] at h
  rw [eq_div_iff hρ]
  field_simp at h
  linear_combination h

end View

theorem slow_of_order {j : ℕ} (b : Point A₀) (o : b.join.Order j) : b.data.obs b.T ≠ 0 := by
  let hd := b.arc.domain
  let hc := b.arc.charZero
  let hk := charZero_of_injective_algebraMap
    (IsFractionRing.injective b.arc.Q (FractionRing b.arc.Q))
  obtain ⟨v⟩ := b.realize (K := FractionRing b.arc.Q)
  exact v.exclude_of_order o

end Point

theorem Join.obs_visible_of_order {b : Join A₀} {j : ℕ} (o : b.Order j) {x : E3} (hx : x ∈ b.S) :
    Visible b.f x ((terms b.f).obs (along b.f.T)) :=
  let a : Point A₀ := ⟨b,x,hx⟩
  a.pair.obs.visible.mp (a.slow_of_order o)

end
end QS.Meridian.High
