module

public import QS.Proofs.CoreZeroGainTravel
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Positivity

/-! The tilt conditions along any converging family of orbits. Adapt the vanishing rows of
`CoreZeroFitTilt` with the trivial bound 1 and then use the actual small low jets as a common
scale. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch.Travel

open scoped ContDiff
open Set Filter Topology Asymptotics CoreVariation Background

noncomputable section

variable {c : Patch} (a : c.Travel)

theorem drift_small {f : Field} (s : c.Sm f)
    (e : Small (a.track.raw (dir (lift c.D) f) 0 0 0)) :
    Small (a.track.raw (dir c.m.speed f) 0 0 0) := by
  have z : c.m.Fades a.track := a.fade
  have x := (z.u 0 0 0).mul (a.near.raw_bound (c.basis.dir_smooth s c.basis.sx) 0 0 0)
  have y := (z.w 0 0 0).mul (a.near.raw_bound (c.basis.dir_smooth s c.basis.sy) 0 0 0)
  have d := (z.h 0 0 0).mul (a.near.raw_bound (c.basis.dir_smooth s c.basis.sd) 0 0 0)
  apply (((e.add x).add y).add d).congr
  filter_upwards with v
  let p := a.track.point v
  change dir c.basis.D f p + c.m.u p * dir c.basis.X f p +
    c.m.w p * dir c.basis.Y f p + c.m.h p * dir c.basis.D f p = dir c.m.speed f p
  simp only [Motion.speed,dir,map_add,map_smul,smul_eq_mul]

theorem tilt_of
    {f : Field} (e : c.LowTilt a.track 1 f) : Tilt (a.track.raw f) 1 := by
  refine ⟨a.near.raw_bound e.sm,e.first,e.vanish,?_⟩
  intro i j h
  let g := c.basis.jet f i j 0
  have s : c.Sm g := c.basis.smooth e.sm _ _ _
  have z : Small (a.track.raw (dir (lift c.D) g) 0 0 0) := by
    apply (e.last i j h).congr
    filter_upwards [a.track.mem] with v hv
    exact (c.basis.djet e.sm i j 0 hv).symm
  have k := a.drift_small s z
  have u := a.conv.eventually (c.hw.open_fit.mem_nhds (c.hw.around a.onCore))
  rw [← k.shadow_zero]
  apply shadow_diff (a.near.raw_bound e.sm _ _ _) k.bound
  filter_upwards [u,whole_period.mp a.track.mem] with r hr ht
  have hx := (c.hw.within hr).1
  have A := c.b.core.extended.action
  constructor
  · change g (a.z r,c.b.Φ (2*Real.pi) (a.z r)) = g (a.z r,c.b.Φ 0 (a.z r))
    rw [A.period hx,A.zero _ hx]
  · intro t hy
    have v : HasDerivAt (fun t => a.track.point (r,t)) (c.m.speed (a.track.point (r,t))) t := by
      rw [c.generator (ht t hy)]
      exact (hasDerivAt_const t (a.z r)).prodMk (A.velocity _ hx t)
    exact (c.df s (ht t hy)).hasFDerivAt.comp_hasDerivAt t v


theorem speed_low :
    c.Reduced a.track 1 c.m.u ∧ c.Reduced a.track 1 c.m.w ∧
      c.Reduced a.track 1 c.m.h := by
  exact ⟨⟨c.m.su,a.fade.u,fun i j k _ => a.near.raw_bound c.m.su i j k⟩,
    ⟨c.m.sw,a.fade.w,fun i j k _ => a.near.raw_bound c.m.sw i j k⟩,
    ⟨c.m.sh,a.fade.h,fun i j k _ => a.near.raw_bound c.m.sh i j k⟩⟩

theorem angle_low :
    c.Reduced a.track 1 (dir c.basis.D c.ψ) := by
  obtain ⟨u,w,h⟩ := a.speed_low
  have sx : c.Sm (dir c.basis.X c.ψ) := c.basis.dir_smooth c.sψ c.basis.sx
  have sy : c.Sm (dir c.basis.Y c.ψ) := c.basis.dir_smooth c.sψ c.basis.sy
  have sd : c.Sm (dir c.basis.D c.ψ) := c.basis.dir_smooth c.sψ c.basis.sd
  exact (((u.mul a.near sx.neg).sum (w.mul a.near sy.neg)).sum (h.mul a.near sd.neg)).eq
    sd c.angular_row.symm

theorem primitive_tilt (v : Spatial) (s : c.Sm v)
    (r : Motion.Flat a.track (dir (lift c.D) (dir (lift v) c.ψ)))
    :
    c.LowTilt a.track 1 (dir (lift v) c.ψ) := by
  have d := Short.grad s
  have e (i j k) : a.track.raw (dir (lift v) c.ψ) i j (k+1) =
      a.track.raw (dir (lift c.D) (dir (lift v) c.ψ)) i j k := by
    unfold Track.raw
    rw [show lift c.D = c.basis.D from rfl,c.basis.innerD]
  refine ⟨d.smooth,?_,?_,?_⟩
  · exact fun i j k _ => a.near.raw_bound d.smooth i j k
  · intro i j k he
    cases k with
    | zero => exact a.near.raw_small d.smooth _ _ _ fun _ hp =>
        (d.jet i j).small (by omega) hp
    | succ k => rw [e]; exact r _ _ _
  · intro i j _
    rw [e i j 0]
    exact r _ _ _

theorem commute_low {f g : Field} (h : EqOn f g c.U)
    (r : Motion.Flat a.track g) (o : a.track.Order g 1 1) :
    Motion.Flat a.track f ∧ a.track.Order f 1 1 := by
  have e (i j k) : a.track.raw g i j k =ᶠ[sweep] a.track.raw f i j k :=
    a.track.mem.mono fun _ hv => (c.basis.jet_eq h _ _ _ hv).symm
  exact ⟨fun _ _ _ => (r _ _ _).congr (e _ _ _),
    fun i j k l => (o i j k l).congr' (e _ _ _) (EventuallyEq.refl _ _)⟩

theorem primitive_x :
    c.LowTilt a.track 1 (dir (lift c.X) c.ψ) := by
  have e := a.angle_low
  have h := a.commute_low (c.basis.cd c.basis.sx c.basis.xd c.sψ)
    (e.fade.x e.sm) (e.order.x (L := 1) e.sm)
  exact a.primitive_tilt _ c.sX h.1

theorem primitive_y :
    c.LowTilt a.track 1 (dir (lift c.Y) c.ψ) := by
  have e := a.angle_low
  have h := a.commute_low (c.basis.cd c.basis.sy c.basis.yd c.sψ)
    (e.fade.y e.sm) (e.order.y (L := 1) e.sm)
  exact a.primitive_tilt _ c.sY h.1

theorem inclinations : Tilt (a.track.raw c.g) 1 ∧ Tilt (a.track.raw c.k) 1 := by
  obtain ⟨u,w,h⟩ := a.speed_low
  have g : c.Sm (-c.g) := c.sg.neg
  have k : c.Sm (-c.k) := c.sk.neg
  have i : c.Sm (-c.inv) := c.sinv.neg
  have p : Small (a.track.raw c.inv 0 0 1) :=
    a.near.raw_small c.sinv _ _ _ fun _ hp => c.dinv_core hp
  have r : Small (a.track.raw (-c.inv) 0 0 1) := by
    apply a.near.raw_small i
    intro y hy
    change fderiv ℝ (-c.inv) y (lift c.D y) = 0
    rw [fderiv_neg,neg_apply,show fderiv ℝ c.inv y (lift c.D y) = 0 from c.dinv_core hy,neg_zero]
  refine ⟨a.tilt_of ?_,a.tilt_of ?_⟩
  · exact ((u.low.sum (h.mul a.near g).low).sum
      ((a.primitive_y).mul a.near c.sinv (.inl p))).change c.sg c.radial
  · exact ((w.low.sum (h.mul a.near k).low).sum
      ((a.primitive_x).mul a.near i (.inl r))).change c.sk c.vertical_ratio


abbrev Low := Fin 2 × Fin 2 × Fin 3

def piece (x y : Series) (l : Low) (v : Index) :=
  |x l.1 l.2.1 l.2.2 v| + |y l.1 l.2.1 l.2.2 v|

def lowSum (x y : Series) : Signal := fun v => ∑ l : Low, piece x y l v

theorem lowSum_small {x y : Series} (p : Tilt x 1) (q : Tilt y 1) : Small (lowSum x y) := by
  have h (l : Low) : Small (piece x y l) := by
    have b : l.1.val + l.2.1.val < 3 := by omega
    have u : Tendsto (x l.1 l.2.1 l.2.2) sweep (𝓝 0) := p.vanish _ _ _ b
    have v : Tendsto (y l.1 l.2.1 l.2.2) sweep (𝓝 0) := q.vanish _ _ _ b
    unfold Small piece
    simpa only [abs_zero,zero_add] using! u.abs.add v.abs
  unfold Small lowSum
  simpa only [Finset.sum_const_zero] using
    (show Tendsto (fun v => ∑ l : Low, piece x y l v) sweep (𝓝 (∑ _l : Low, (0:ℝ))) from
      tendsto_finsetSum _ fun l _ => h l)

theorem lowSum_both {x y : Series} (i j k) (h : wt i j k ≤ 2) :
    x i j k =O[sweep] lowSum x y ∧ y i j k =O[sweep] lowSum x y := by
  unfold wt at h
  let l : Low := (⟨i,by omega⟩,⟨j,by omega⟩,⟨k,by omega⟩)
  have b (v) : |x i j k v| + |y i j k v| ≤ ‖lowSum x y v‖ := by
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    exact Finset.single_le_sum (f := fun l => piece x y l v)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
  constructor
  · exact isBigO_of_le _ (fun v => (le_add_of_nonneg_right (abs_nonneg _)).trans (b v))
  · exact isBigO_of_le _ (fun v => (le_add_of_nonneg_left (abs_nonneg _)).trans (b v))

theorem common :
    ∃ T, Small T ∧ Tilt (a.track.raw c.g) T ∧ Tilt (a.track.raw c.k) T := by
  obtain ⟨g,k⟩ := a.inclinations
  exact ⟨_,lowSum_small g k,⟨g.bounded,fun _ _ _ l => (lowSum_both _ _ _ l).1,
    g.vanish,g.still⟩,⟨k.bounded,fun _ _ _ l => (lowSum_both _ _ _ l).2,k.vanish,k.still⟩⟩

end
end QS.CoreZero.Cylinder.Patch.Travel
