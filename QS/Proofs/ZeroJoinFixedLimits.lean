module

public import QS.Proofs.ZeroJoinFixedData

/-! Algebra of normalized limits along a moving point in the slab. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

variable {branch : Branch}

open Set Filter Topology
open scoped ContDiff

variable {b : Scale branch} {g j : E3 → ℝ}

variable {x : E3}

theorem diff_congr (W : E3 → E3) (he : ∀ z ∈ b.U, g z = j z) (hx : x ∈ b.U) :
    along W g x = along W j x := by
  have eq : g =ᶠ[𝓝 x] j := eventually_of_mem (b.reg.isOpen.mem_nhds hx) fun z hz => he z hz
  rw [along, along, eq.fderiv_eq]

theorem diff_add (W : E3 → E3) (hx : x ∈ b.U)
    (hg : ContDiffOn ℝ ∞ g b.U) (hj : ContDiffOn ℝ ∞ j b.U) :
    along W (fun z => g z + j z) x = along W g x + along W j x := by
  rw [along, along, along, fderiv_fun_add (b.reg.diff hg hx) (b.reg.diff hj hx), add_apply]

theorem diff_mul (W : E3 → E3) (hx : x ∈ b.U)
    (hg : ContDiffOn ℝ ∞ g b.U) (hj : ContDiffOn ℝ ∞ j b.U) :
    along W (fun z => j z * g z) x = along W j x * g x + j x * along W g x := by
  simp only [along, fderiv_fun_mul (b.reg.diff hj hx) (b.reg.diff hg hx),
    add_apply, smul_apply, smul_eq_mul]
  ring

variable (b) in
theorem const (a : ℝ) : High.Inv b.f b.U (fun _ => a) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩

section
variable (b)

theorem rho : High.Inv b.f b.U b.f.ρ := ⟨b.reg.smooth_rho, fun z _ => b.reg.inv_rho z⟩
theorem ell : High.Inv b.f b.U b.f.ℓ := ⟨b.reg.smooth_ell, fun _ hz => b.reg.inv_ell hz⟩
theorem speed : High.Inv b.f b.U b.f.b := ⟨b.reg.smooth_b, fun _ hz => b.reg.inv_b hz⟩
theorem pair : High.Inv b.f b.U b.f.A :=
  ⟨b.reg.smooth_A, fun z _ φ => congrArg b.f.pair (b.reg.invariant z φ)⟩
theorem pitch : High.Inv b.f b.U b.f.pitch := ⟨b.reg.smooth_omega, fun _ hz => b.reg.inv_pitch hz⟩
theorem bigL : High.Inv b.f b.U b.f.L := ⟨b.reg.smooth_L, fun _ hz => b.reg.inv_L hz⟩
theorem eta : High.Inv b.f b.U b.f.η := b.bigL.mul b.pitch
theorem Iprime : High.Inv b.f b.U b.f.Iprime := ⟨b.reg.smooth_Iprime, fun _ hz => b.reg.inv_Iprime hz⟩
theorem k : High.Inv b.f b.U b.f.k := ⟨b.reg.smooth_k, fun _ hz => b.reg.inv_k hz⟩
theorem q : High.Inv b.f b.U b.f.q := ⟨b.reg.smooth_q, fun _ hz => b.reg.inv_q hz⟩
theorem t : High.Inv b.f b.U b.f.t := ⟨b.reg.smooth_t, fun _ hz => b.reg.inv_t hz⟩
theorem z : High.Inv b.f b.U b.f.z := ⟨b.reg.smooth_z, fun _ hz => b.reg.inv_z hz⟩

end

noncomputable def e (b : Scale branch) := along b.f.P (b.f.d b.v)
noncomputable def pe (b : Scale branch) := along b.f.P b.e
noncomputable def s (b : Scale branch) := along b.f.X (b.f.u b.v)

theorem invs (b : Scale branch) : High.Invariants b.f b.U (High.terms b.f) := High.invariants b.reg

theorem invγ (b : Scale branch) : High.Inv b.f b.U (High.terms b.f).γ :=
  (b.invs.A.mul b.invs.H).mul b.invs.c

namespace Pick

structure Seen (p : b.Pick) (g : E3 → ℝ) (a : ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ g b.U
  lim : Tendsto (fun ε => b.m g ε (p.x ε)) b.filt (𝓝 a)

variable {p : b.Pick} {r c : ℂ}

theorem Seen.congr (hg : p.Seen g r) (he : ∀ z ∈ b.U, g z = j z) (ha : r = c) :
    p.Seen j c := by
  subst c
  refine ⟨hg.smooth.congr (fun z hz => (he z hz).symm), hg.lim.congr' ?_⟩
  exact p.loc.mono fun ε hε => coeff_congr b.reg hε (fun {z} hz => he z hz)

theorem Seen.add (hg : p.Seen g r) (hj : p.Seen j c) :
    p.Seen (fun z => g z + j z) (r+c) := by
  refine ⟨hg.smooth.add hj.smooth, (hg.lim.add hj.lim).congr' ?_⟩
  exact p.loc.mono fun ε hε => (coeff_add b.reg hε hg.smooth hj.smooth).symm

theorem Seen.mul (hg : p.Seen g r) (hj : High.Inv b.f b.U j) :
    p.Seen (fun z => j z * g z) ((j p.point : ℂ) * r) := by
  refine ⟨hj.smooth.mul hg.smooth,
    (((Complex.continuous_ofReal.tendsto _).comp (p.eval hj.smooth.continuousOn)).mul
      hg.lim).congr' ?_⟩
  exact p.loc.mono fun ε hε => (coeff_mul (hj.eq _ hε)).symm

theorem Seen.neg (hg : p.Seen g r) : p.Seen (fun z => -g z) (-r) :=
  (hg.mul (b.const (-1))).congr (by intros; simp) (by simp)

theorem Seen.sub (hg : p.Seen g r) (hj : p.Seen j c) : p.Seen (fun z => g z - j z) (r-c) :=
  (hg.add hj.neg).congr (by intros; simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])

theorem Seen.R (hg : p.Seen g r) : p.Seen (along b.f.R g) (freq b.n * r) := by
  refine ⟨b.reg.smooth_along b.f.smooth_R.contDiffOn hg.smooth,
    (tendsto_const_nhds.mul hg.lim).congr' ?_⟩
  exact p.loc.mono fun ε hε => (coeff_R b.reg hg.smooth hε b.hn).symm

theorem Seen.Tdir (hg : p.Seen (along b.f.T g) r) (hs : ContDiffOn ℝ ∞ g b.U) :
    Tendsto (fun ε => dir b.f.T (b.m g ε) (p.x ε)) b.filt (𝓝 r) :=
  hg.lim.congr' <| p.loc.mono fun _ hε => (coeff_dir b.reg hs hε (b.reg.equiv_T hε)).symm

theorem Seen.Xdir (hg : p.Seen (along b.f.X g) r) (hs : ContDiffOn ℝ ∞ g b.U) :
    Tendsto (fun ε => dir b.f.X (b.m g ε) (p.x ε)) b.filt (𝓝 r) :=
  hg.lim.congr' <| p.loc.mono fun _ hε => (coeff_dir b.reg hs hε (b.reg.equiv_X hε)).symm

variable (p)

theorem seen (i : Fin 6) : p.Seen (b.y i) (p.val (b.y i)) :=
  ⟨b.smooth i, p.lim_field i⟩

noncomputable def dv := p.val (b.f.d b.v)
noncomputable def uv := p.val (b.f.u b.v)
noncomputable def hv := p.val b.H
theorem d : p.Seen (b.f.d b.v) p.dv := by cases branch <;> exact p.seen 1
theorem u : p.Seen (b.f.u b.v) p.uv := by cases branch <;> exact p.seen 2
theorem h : p.Seen b.H p.hv := by cases branch <;> exact p.seen 4

section
variable {b : Scale .zero} (p : b.Pick)
theorem a : p.Seen (b.f.a b.v) (p.val (b.f.a b.v)) := p.seen 0
theorem w : p.Seen (along b.f.X (b.f.a b.v)) (p.val (along b.f.X (b.f.a b.v))) := p.seen 3
theorem weighted : p.Seen (fun z => b.f.A z * along b.f.X (b.f.u b.v) z)
    (p.val (fun z => b.f.A z * along b.f.X (b.f.u b.v) z)) := p.seen 5
end

section
variable {b : Scale .nonzero} (p : b.Pick)
noncomputable def yv := p.val (b.f.y b.v)
noncomputable def ev := p.val b.e
noncomputable def pv := p.val b.pe

theorem y : p.Seen (b.f.y b.v) p.yv := p.seen 0
theorem e : p.Seen b.e p.ev := p.seen 3
theorem pe : p.Seen b.pe p.pv := p.seen 5
end

end Pick
end QS.Meridian.Fixed.Scale
