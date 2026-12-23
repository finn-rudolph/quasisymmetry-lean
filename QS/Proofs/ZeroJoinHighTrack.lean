module

public import QS.Proofs.ZeroJoinHighView
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Analytic scalar traces represent elements of the tangential fraction
field. Equality in the field implies equality of traces on the entire
joining torus, including at inflections. -/

@[expose] public section
namespace QS.Meridian.High.Point.View

variable {A₀ : ℝ}

open Set
open scoped ContDiff
noncomputable section

variable {b : Point A₀} {K : Type} [Field K] {v : b.View K}
    {u w : E3 → ℝ} {x y : K}

structure Track (v : b.View K) (x : K) (u : E3 → ℝ) : Prop where
  trace : b.join.Trace u
  rep : ∃ a, b.Rel a u ∧ v.p a = x

theorem track (v : b.View K) {a} (h : b.Rel a u) (ht : b.join.Trace u) :
    v.Track (v.p a) u := ⟨ht,_,h,rfl⟩

/-- A smooth representative zero on the torus has zero tangential jet. -/
theorem on_zero (v : b.View K) {a} {u : E3 → ℝ} (ha : b.Rel a u) (he : EqOn u 0 b.join.S) :
    v.p a = 0 := by
  apply (v.zero _).mpr
  intro n
  induction n generalizing a u with
  | zero => exact ha.val.trans (he b.mem)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih ha.T
    have e := Join.eq_tangent (b := b.join) ha.smooth contDiffOn_const he
    intro z hz
    exact (e hz).trans (by simp [along])

namespace Track

theorem zero : v.Track 0 0 :=
  ⟨Join.Trace.const _,0,Rel.zero,v.p.map_zero⟩
theorem one : v.Track 1 1 :=
  ⟨Join.Trace.const _,1,Rel.one,v.p.map_one⟩
theorem num (r : ℝ) : v.Track (v.num r) (fun _ => r) :=
  v.track (b.rc _) (Join.Trace.const _)
theorem add (h : v.Track x u) (k : v.Track y w) : v.Track (x+y) (u+w) := by
  obtain ⟨a,ha,rfl⟩ := h.rep
  obtain ⟨c,hc,rfl⟩ := k.rep
  exact ⟨h.trace.add k.trace,_,ha.add hc,v.p.map_add _ _⟩
theorem sub (h : v.Track x u) (k : v.Track y w) : v.Track (x-y) (u-w) := by
  obtain ⟨a,ha,rfl⟩ := h.rep
  obtain ⟨c,hc,rfl⟩ := k.rep
  exact ⟨h.trace.sub k.trace,_,ha.sub hc,v.p.map_sub _ _⟩
theorem neg (h : v.Track x u) : v.Track (-x) (-u) := by
  obtain ⟨a,ha,rfl⟩ := h.rep
  exact ⟨h.trace.neg,_,ha.neg,v.p.map_neg _⟩
theorem mul (h : v.Track x u) (k : v.Track y w) : v.Track (x*y) (u*w) := by
  obtain ⟨a,ha,rfl⟩ := h.rep
  obtain ⟨c,hc,rfl⟩ := k.rep
  exact ⟨h.trace.mul k.trace,_,ha.mul hc,v.p.map_mul _ _⟩
theorem T (h : v.Track x u) : v.Track (v.T x) (along b.f.T u) := by
  obtain ⟨a,ha,rfl⟩ := h.rep
  exact ⟨h.trace.T,_,ha.T,(v.map _).symm⟩

theorem vanish (h : v.Track x u) (hz : x = 0) : EqOn u 0 b.join.S := by
  obtain ⟨a,ha,rfl⟩ := h.rep
  apply h.trace.propagate b.mem
  intro n
  have hr : b.Rel (b.T^[n] a) ((along b.f.T)^[n] u) := by
    clear hz h
    induction n with
    | zero => exact ha
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact ih.T
  exact hr.val.symm.trans ((v.zero _).mp hz n)

theorem equal (h : v.Track x u) (k : v.Track y w) (he : x = y) : EqOn u w b.join.S :=
  fun _ hy => sub_eq_zero.mp ((h.sub k).vanish (sub_eq_zero.mpr he) hy)

theorem is_zero (h : v.Track x u) (he : EqOn u 0 b.join.S) : x = 0 := by
  obtain ⟨a,ha,rfl⟩ := h.rep
  exact v.on_zero ha he

theorem exists_ne (h : v.Track x u) (hn : x ≠ 0) : ∃ z ∈ b.join.S, u z ≠ 0 := by
  by_contra! he
  exact hn (h.is_zero fun _ hz => he _ hz)

end Track

def Analytic (v : b.View K) (x : K) : Prop := ∃ u, v.Track x u

namespace Analytic

theorem add (hx : v.Analytic x) (hy : v.Analytic y) : v.Analytic (x+y) := by
  obtain ⟨_,h⟩ := hx; obtain ⟨_,k⟩ := hy; exact ⟨_,h.add k⟩
theorem sub (hx : v.Analytic x) (hy : v.Analytic y) : v.Analytic (x-y) := by
  obtain ⟨_,h⟩ := hx; obtain ⟨_,k⟩ := hy; exact ⟨_,h.sub k⟩
theorem mul (hx : v.Analytic x) (hy : v.Analytic y) : v.Analytic (x*y) := by
  obtain ⟨_,h⟩ := hx; obtain ⟨_,k⟩ := hy; exact ⟨_,h.mul k⟩
theorem neg (hx : v.Analytic x) : v.Analytic (-x) := by
  obtain ⟨_,h⟩ := hx; exact ⟨_,h.neg⟩
theorem T (hx : v.Analytic x) : v.Analytic (v.T x) := by
  obtain ⟨_,h⟩ := hx; exact ⟨_,h.T⟩
theorem num (c : ℝ) : v.Analytic (v.num c) := ⟨_,Track.num _⟩
theorem one : v.Analytic 1 := ⟨_,Track.one⟩
theorem zero : v.Analytic 0 := ⟨_,Track.zero⟩
theorem two : v.Analytic 2 := by rw [← one_add_one_eq_two]; exact one.add one

end Analytic

variable (v)

theorem speed : v.Track (v.p b.speed) b.f.b := v.track b.rs b.join.trace_b
theorem rho : v.Track (v.p b.r) b.f.ρ := v.track b.rr b.join.trace_rho
theorem curvature : v.Track (v.p b.k) b.f.k := v.track b.rk b.join.trace_k
theorem radial : v.Track (v.p b.t) b.f.t := v.track b.rt b.join.trace_t
theorem slope : v.Track (v.p b.g) b.f.g := v.track b.rg b.join.trace_g
theorem clock : v.Track v.C (b.f.b*b.f.ρ^2) := by
  unfold C Point.C
  rw [v.p.map_mul,map_pow,sq,sq]
  exact v.speed.mul (v.rho.mul v.rho)

theorem k_ne : v.p b.k ≠ 0 :=
  fun h => b.join.curved b.mem (v.curvature.vanish h)
theorem speed_ne : v.p b.speed ≠ 0 := fun h => (b.reg.b_pos b.inside).ne'
  (b.rs.val.symm.trans (v.vanishing h))
theorem rho_ne : v.p b.r ≠ 0 := fun h => (b.reg.rho_pos b.inside).ne'
  (b.rr.val.symm.trans (v.vanishing h))

theorem Itrack : v.Track v.I b.f.Iprime := by
  refine v.track b.rI ((v.clock.trace.inv ?_).congr
    ⟨b.reg.smooth_Iprime,fun _ hx => b.reg.inv_Iprime hx⟩ ?_)
  · exact fun _ hx => mul_ne_zero (b.reg.b_pos hx).ne' (pow_ne_zero _ (b.reg.rho_pos hx).ne')
  · intro x _
    simp [Meridian.Iprime,one_div]

theorem J_ne : v.p b.data.J ≠ 0 :=
  fun h => Join.J_nonzero b.mem ((v.track b.pair.J b.join.trace_J).vanish h)

theorem i_ne_of_gamma (hγ : EqOn (terms b.f).γ 0 b.join.S) :
    v.p (b.data.block b.T).i ≠ 0 := by
  change v.p (b.data.I * b.data.Δ) ≠ 0
  rw [v.p.map_mul]
  exact mul_ne_zero v.Ine fun h => Join.delta_nonzero hγ b.mem
    ((v.track b.pair.Δ (b.join.trace_delta hγ)).vanish h)

theorem inverse_track {x : K} {u : E3 → ℝ} (h : v.Track x u) (hx : x ≠ 0)
    (hu : ∀ y ∈ b.U, u y ≠ 0) : v.Track x⁻¹ u⁻¹ := by
  have hs := h.trace.inv hu
  obtain ⟨a,ha,rfl⟩ := h.rep
  refine ⟨hs,b.ofFun hs.smooth,b.rel _,?_⟩
  apply mul_right_cancel₀ hx
  rw [inv_mul_cancel₀ hx,← v.p.map_mul,← v.p.map_one]
  exact congrArg v.p (((b.rel hs.smooth).mul ha).same Rel.one fun _ hy => inv_mul_cancel₀ (hu _ hy))

end
end QS.Meridian.High.Point.View
