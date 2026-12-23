module

public import QS.Proofs.ZeroJoinFixedModes
public import QS.Proofs.ZeroJoinHighLink

/-! Fixed frequencies. Both arguments normalize six modes on shrinking slabs,
take simultaneous limits with an ultrafilter and select new points on each slab.
The central pairing determines the six fields. At zero pairing use a and Xa,
at nonzero pairing use y and Pd. The latter case also has a pressure increment
G whose critical points detect zeros of H. -/

@[expose] public section

namespace QS.Meridian.Fixed

open Set Filter Topology Metric
open scoped ContDiff

inductive Branch where
  | zero
  | nonzero

variable {k : Branch}

/-- Extra geometric information used in the nonzero-pairing branch. -/
structure Contact (f : Meridian) (C U : Set E3) (c : ℝ) where
  pairing : f.pair c ≠ 0
  iso : ∀ z ∈ C, f.ψ z = c → (High.terms f).H z = 0
  G : E3 → ℝ
  smooth_G : ContDiffOn ℝ ∞ G U
  level_G : ∀ z ∈ C, f.ψ z = c → G z = 0
  normal_G : ∀ z ∈ C, f.ψ z = c → (along f.X G z = 0 ↔ (High.terms f).β z = 0)
  touch : ∀ z ∈ U, along f.T G z = 0 → (High.terms f).H z = 0

def Conditions (k : Branch) (f : Meridian) (C U : Set E3) (c : ℝ) : Type :=
  match k with
  | .zero => PLift (f.pair c = 0)
  | .nonzero => Contact f C U c

noncomputable def fields (k : Branch) (f : Meridian) (v : E3 → E3) (H : E3 → ℝ) :
    Fin 6 → E3 → ℝ :=
  match k with
  | .zero => ![f.a v, f.d v, f.u v, along f.X (f.a v), H, fun z => f.A z * along f.X (f.u v) z]
  | .nonzero => ![f.y v, f.d v, f.u v, along f.P (f.d v), H, along f.P (along f.P (f.d v))]

structure Family (k : Branch) where
  f : Meridian
  v : E3 → E3
  H : E3 → ℝ
  B : E3 → E3
  Ψ : E3 → ℝ
  S : Set E3
  C : Set E3
  U : Set E3
  D : ℝ → Set E3
  c : ℝ
  τ : ℝ
  n : ℤ
  hn : n ≠ 0
  side : τ = 1 ∨ τ = -1
  conditions : Conditions k f C U c
  data : Inputs f S C U D v B Ψ H
  slab : ∀ ε, D ε = {z ∈ C | τ * (f.ψ z - c) ∈ Icc 0 ε}
  inv : ∀ ε, ∀ z ∈ D ε, ∀ φ, rotatePoint f.o f.e φ z ∈ D ε
  shrink : ∀ᶠ ε in 𝓝[>] (0:ℝ), D ε ⊆ interior C
  div : ∀ z ∈ U, divergence v z = 0

namespace Family

variable (b : Family k)

theorem reg : b.f.Regular b.U := b.data.regular
theorem sub (ε : ℝ) : b.D ε ⊆ b.U := (b.data.slabs.subset ε).trans b.data.slabs.inside

theorem compact (ε : ℝ) : IsCompact (b.D ε) := by
  rw [b.slab]
  have h : ContinuousOn (fun z => b.τ * (b.f.ψ z - b.c)) b.C :=
    continuousOn_const.mul ((b.reg.smooth.continuousOn.mono b.data.slabs.inside).sub continuousOn_const)
  exact b.data.slabs.compact.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed b.data.slabs.compact.isClosed isClosed_Icc)
    (fun _ hz => hz.1)

theorem smooth (i : Fin 6) : ContDiffOn ℝ ∞ (fields k b.f b.v b.H i) b.U := by
  have h := b.data.unknowns
  cases k <;> fin_cases i
  · exact h.a.smooth
  · exact h.d.smooth
  · exact h.u.smooth
  · exact b.reg.smooth_along b.reg.smooth_X h.a.smooth
  · exact h.defect.smooth
  · exact h.weighted.smooth
  · exact h.y.smooth
  · exact h.d.smooth
  · exact h.u.smooth
  · exact h.e.smooth
  · exact h.defect.smooth
  · exact b.reg.smooth_along b.reg.smooth_P h.e.smooth

noncomputable def F := amplitude b.D b.v
noncomputable def y (i : Fin 6) := fields k b.f b.v b.H i
noncomputable def state (M : ℝ) (z : E3) (i : Fin 6) := coeff b.f b.n M (b.y i) z

theorem state_cont (M : ℝ) : ContinuousOn (b.state M) b.U :=
  continuousOn_pi.mpr fun i => (smooth_coeff b.reg (b.smooth i) b.n M).continuousOn

end Family

structure Scale (k : Branch) extends Family k where
  l : Ultrafilter ℝ
  small : (l : Filter ℝ) ≤ 𝓝[>] (0:ℝ)
  M : ℝ → ℝ
  loss : ℝ
  loss_pos : 0 < loss
  loss_le : loss ≤ 1 / 2
  pos : ∀ᶠ ε in (l : Filter ℝ), 0 < M ε ∧ toFamily.F ε ^ (3 / 2 - loss) ≤ M ε
  bound : ∀ᶠ ε in (l : Filter ℝ), ∀ z ∈ D ε, ‖toFamily.state (M ε) z‖ ≤ 1

namespace Scale

abbrev contact (b : Scale .nonzero) : Contact b.f b.C b.U b.c := b.conditions

variable (b : Scale k)

noncomputable abbrev filt := (b.l : Filter ℝ)
noncomputable def m (g : E3 → ℝ) (ε : ℝ) := coeff b.f b.n (b.M ε) g
theorem smooth_m {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g b.U) (ε : ℝ) :
    ContDiffOn ℝ ∞ (b.m g ε) b.U := smooth_coeff b.reg hg _ _

theorem tends : Tendsto id b.filt (𝓝 (0:ℝ)) :=
  tendsto_id.mono_right (b.small.trans nhdsWithin_le_nhds)

theorem tends_F : Tendsto b.F b.filt (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds b.tends (.of_forall b.data.estimates.rapid.nonneg) ?_
  simpa only [Family.F, filt, pow_one, id_eq] using (b.data.estimates.rapid.small 1).filter_mono b.small

/-- A potentially different point in each closed slab. -/
structure Pick where
  x : ℝ → E3
  mem : ∀ᶠ ε in b.filt, x ε ∈ b.D ε

end Scale

theorem compact_lim {E : Type} [TopologicalSpace E] [T2Space E] [Nonempty E] {K : Set E}
    (hk : IsCompact K) {l : Ultrafilter ℝ} {u : ℝ → E} (hu : ∀ᶠ i in (l : Filter ℝ), u i ∈ K) :
    limUnder (l : Filter ℝ) u ∈ K ∧ Tendsto u (l : Filter ℝ) (𝓝 (limUnder (l : Filter ℝ) u)) := by
  obtain ⟨z,hz,ht⟩ := hk.ultrafilter_le_nhds' (l.map u) hu
  have h : Tendsto u (l : Filter ℝ) (𝓝 z) := ht
  rw [h.limUnder_eq]
  exact ⟨hz,h⟩

namespace Scale.Pick

variable {b : Scale k} (p : b.Pick)

noncomputable def point := limUnder b.filt p.x
noncomputable def val (g : E3 → ℝ) := limUnder b.filt (fun ε => b.m g ε (p.x ε))

theorem loc : ∀ᶠ ε in b.filt, p.x ε ∈ b.U := p.mem.mono fun ε h => b.sub ε h

theorem point_spec : p.point ∈ b.C ∧ Tendsto p.x b.filt (𝓝 p.point) :=
  compact_lim b.data.slabs.compact (p.mem.mono fun ε h => b.data.slabs.subset ε h)

theorem inside : p.point ∈ b.U := b.data.slabs.inside p.point_spec.1

theorem eval {E : Type} [TopologicalSpace E] {g : E3 → E} (hg : ContinuousOn g b.U) :
    Tendsto (fun ε => g (p.x ε)) b.filt (𝓝 (g p.point)) :=
  (hg.continuousAt (b.reg.isOpen.mem_nhds p.inside)).tendsto.comp p.point_spec.2

theorem level : b.f.ψ p.point = b.c := by
  have ht := (tendsto_const_nhds (x := b.τ)).mul
    ((p.eval b.reg.smooth.continuousOn).sub (tendsto_const_nhds (x := b.c)))
  have he : b.τ * (b.f.ψ p.point - b.c) = 0 := by
    apply tendsto_nhds_unique ht
    have hs := p.mem.mono fun ε h => (show p.x ε ∈ {z ∈ b.C |
      b.τ * (b.f.ψ z - b.c) ∈ Icc 0 ε} from b.slab ε ▸ h).2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b.tends
      (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by rcases b.side with h | h <;> simp [h]))

theorem pairing {b : Scale .zero} (p : b.Pick) : b.f.A p.point = 0 := by
  rw [A, p.level]
  exact (show PLift (b.f.pair b.c = 0) from b.conditions).down

theorem pairing_ne {b : Scale .nonzero} (p : b.Pick) : b.f.A p.point ≠ 0 := by
  rw [A, p.level]
  exact b.contact.pairing

theorem H_zero {b : Scale .nonzero} (p : b.Pick) : (High.terms b.f).H p.point = 0 :=
  b.contact.iso _ p.point_spec.1 p.level

theorem lim_field (i : Fin 6) :
    Tendsto (fun ε => b.m (b.y i) ε (p.x ε)) b.filt (𝓝 (p.val (b.y i))) := by
  refine (compact_lim (isCompact_closedBall (0:ℂ) 1) ?_).2
  filter_upwards [p.mem,b.bound] with ε hx hb
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_pi_norm (b.state (b.M ε) (p.x ε)) i).trans (hb _ hx)

end Scale.Pick

end QS.Meridian.Fixed
