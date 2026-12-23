module

public import QS.Proofs.InnerSides
import QS.Lib.Vector3
import QS.Proofs.NestedRegion
import QS.Proofs.AnalyticConstantStrength
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Filled leaves (step C3.1)

For a regular leaf `C` of `m` the filled leaf is `U` without the outside of
`C`. If it lies in a compact subset of `U`, it is compact and connected,
its boundary is `C`, and its complement in `U` is connected (`Shell`). A
regular leaf in the interior of a filled leaf has its own filled leaf
strictly inside. Such leaves exist: the levels of `m` just inside the
boundary. The first filled leaf is the part of the solid inside a flux
surface of the interval on which `m`, a function of the label there, has
nonzero derivative. Only this step uses the given label.
-/

@[expose] public section

namespace QS.Inner

open Set Filter Topology Analytic
open scoped ContDiff

/-- A filled leaf that is connected, with connected complement in `U`, and
does not contain the fixed outer point `w`. -/
structure Shell (U : Set E3) (m : E3 → ℝ) (w : E3) (D : Set E3) : Prop extends Filled U m D where
  conn : IsConnected D
  out : IsPreconnected (U \ D)
  ext : w ∈ U \ D

variable {U Γ C K D V : Set E3} {B : E3 → E3} {p s m T : E3 → ℝ} {w x : E3}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {t : ℝ}

/-- The complement of the outside of a regular leaf `C` is a filled leaf
with boundary `C`, if it lies in a compact subset of `U`. -/
theorem fill (hm : AnalyticOnNhd ℝ m U) (op : IsOpen U) (con : IsPreconnected U)
    (hc : Regular U m C) (hw : w ∈ U \ C) (hk : IsCompact K) (hu : K ⊆ U)
    (sub : U \ outside U C w ⊆ K) :
    Shell U m w (U \ outside U C w) ∧ frontier (U \ outside U C w) = C := by
  let O := outside U C w
  let D := U \ O
  have hop : IsOpen (U \ C) := op.sdiff hc.compact.isClosed
  have ho : IsOpen O := hop.connectedComponentIn
  have hs : C ⊆ D := fun _ h => ⟨hc.sub h, fun h' => (connectedComponentIn_subset _ _ h').2 h⟩
  have eq : D = K ∩ Oᶜ := Subset.antisymm (fun _ h => ⟨sub h,h.2⟩) (fun _ h => ⟨hu h.1,h.2⟩)
  have cp : IsCompact D := eq.symm ▸ hk.inter_right ho.isClosed_compl
  obtain ⟨a,t,ha,h⟩ := signed_side hm op con hc hw
  have fr : frontier D = C := by
    ext x
    rw [cp.isClosed.frontier_eq]
    constructor
    · rintro ⟨hx,hn⟩
      refine boundary_in op hc.compact.isClosed ?_ hx.1 hx.2
      by_contra hn'
      apply hn
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [op.mem_nhds hx.1,isClosed_closure.isOpen_compl.mem_nhds hn'] with y hy hy'
      exact ⟨hy, fun h => hy' (subset_closure h)⟩
    · intro hx
      refine ⟨hs hx, fun hi => ?_⟩
      obtain ⟨V,r,-,-,hr,he⟩ := hc.level
      have hx' : x ∈ leaf V m r := he ▸ hx
      obtain ⟨y,hp,hy,hy'⟩ := ((side_hits (hm _ (hc.sub hx)) (hr _ hx'.1) (h x hx).1 ha).and_eventually
        ((h x hx).2.and (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hi)))).exists
      exact hp.not_ge (hy.mp hy')
  have out : U \ D = O := by
    have hu' : O ⊆ U := fun _ h => (connectedComponentIn_subset _ _ h).1
    exact Subset.antisymm (fun _ h => by_contra fun hn => h.2 ⟨h.1,hn⟩)
      (fun _ h => ⟨hu' h, fun h' => h'.2 h⟩)
  refine ⟨⟨⟨cp,sdiff_subset,?_,a,t,ha,?_⟩, isConnected_fill con hop hc.conn hc.sub w,
    ?_, ?_⟩,fr⟩
  · exact fr.symm ▸ hc
  · exact fun y hy => h y (fr.subset hy)
  · exact out.symm ▸ (show IsPreconnected O from isPreconnected_connectedComponentIn)
  · exact out.symm ▸ (show w ∈ O from mem_connectedComponentIn hw)

/-- Step C3.1 (c). A regular leaf in the interior of a filled leaf has its
filled leaf in that interior as well. -/
theorem Shell.nest (h : Shell U m w D) (hm : AnalyticOnNhd ℝ m U)
    (op : IsOpen U) (con : IsPreconnected U) (hc : Regular U m C) (sub : C ⊆ interior D) :
    Shell U m w (U \ outside U C w) ∧ (U \ outside U C w) ⊆ interior D ∧
      frontier (U \ outside U C w) = C := by
  have hsub : U \ interior D ⊆ U \ C := fun _ h => ⟨h.1, fun h' => h.2 (sub h')⟩
  have hw : w ∈ U \ interior D := ⟨h.ext.1,fun h' => h.ext.2 (interior_subset h')⟩
  have hco : IsPreconnected (U \ interior D) := by
    apply h.out.subset_closure (t := U \ interior D) (fun _ h => ⟨h.1, fun he => h.2 (interior_subset he)⟩)
    rintro z ⟨hz,hn⟩
    rw [mem_closure_iff_frequently]
    have hc' : z ∈ closure Dᶜ := by rwa [closure_compl]
    exact ((mem_closure_iff_frequently.mp hc').and_eventually (op.eventually_mem hz)).mono
      fun _ hh => ⟨hh.2,hh.1⟩
  have HS : U \ outside U C w ⊆ interior D := fun _ hh =>
    by_contra fun hn => hh.2 (hco.subset_connectedComponentIn hw hsub ⟨hh.1,hn⟩)
  obtain ⟨hs,he⟩ := fill hm op con hc (hsub hw) h.compact h.sub (HS.trans interior_subset)
  exact ⟨hs,HS,he⟩

/-- A level of a continuous function in a compact set is compact. -/
theorem compact_level (hk : IsCompact K) (hc : ContinuousOn m K) (t : ℝ) :
    IsCompact (leaf K m t) := by
  refine hk.of_isClosed_subset ?_ (fun _ h => h.1)
  apply isClosed_of_closure_subset
  intro x hx
  have h : closure (leaf K m t) ⊆ K := closure_minimal (fun _ h => h.1) hk.isClosed
  exact ⟨h hx, show m x ∈ ({t} : Set ℝ) from isClosed_singleton.closure_eq.subset
    ((show MapsTo m (leaf K m t) {t} from fun _ hh => hh.2).closure_of_continuousOn
      (hc.mono h) hx)⟩

/-- Step C3.1 (d). The interior of every filled leaf contains a regular
leaf: a component of a nearby level on the inner side. -/
theorem Filled.next (h : Filled U m D) (hm : AnalyticOnNhd ℝ m U) :
    ∃ C, Regular U m C ∧ C ⊆ interior D := by
  obtain ⟨V,t,ho,hu,hr,he⟩ := h.regular.level
  have hs : frontier D ⊆ V := fun _ hz => (he.subset hz).1
  obtain ⟨K,hk,hin,hkv⟩ := exists_compact_between h.regular.compact ho hs
  have hkU := hkv.trans hu
  have hb : IsCompact (frontier K) := hk.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans hk.isClosed.closure_eq.subset)
  have hbk := frontier_subset_closure.trans hk.isClosed.closure_eq.subset
  have hbk' : IsCompact (m '' frontier K) :=
    hb.image_of_continuousOn (hm.continuousOn.mono (hbk.trans hkU))
  have ht : t ∉ m '' frontier K := by
    rintro ⟨z,hz,hz'⟩
    exact hz.2 (hin (he.symm ▸ ⟨hkv (hbk hz),hz'⟩))
  obtain ⟨x,hx⟩ := h.regular.conn.1
  have hxt := (he.subset hx).2
  obtain ⟨a,b,ha,hh⟩ := h.side
  have han := hm x (hu (hs hx))
  obtain ⟨y,hp,hy,hyi,hym⟩ := ((side_hits han (hr x (hs hx)) (hh x hx).1 (neg_ne_zero.mpr ha)).and_eventually
    ((hh x hx).2.and ((isOpen_interior.eventually_mem (hin hx)).and
      (han.continuousAt.eventually (hbk'.isClosed.isOpen_compl.eventually_mem
        (show m x ∉ m '' frontier K by rwa [hxt])))))).exists
  rw [neg_mul, neg_pos] at hp
  have hyD := hy.mpr hp.le
  have hyt : m y ≠ t := fun e => hp.ne (by rw [e, ← hxt, (hh x hx).1, sub_self, mul_zero])
  have eq : leaf (K ∩ D) m (m y) = leaf (interior K ∩ interior D) m (m y) := by
    ext z
    constructor
    · rintro ⟨⟨hz,hz'⟩,hzmy⟩
      refine ⟨⟨by_contra (fun hn => hym ⟨z,⟨subset_closure hz,hn⟩,hzmy⟩),?_⟩,hzmy⟩
      by_contra hn
      exact hyt (hzmy.symm.trans (he.subset ⟨subset_closure hz',hn⟩).2)
    · exact fun h => ⟨⟨interior_subset h.1.1,interior_subset h.1.2⟩,h.2⟩
  have k := compact_level (hk.inter h.compact)
    (hm.continuousOn.mono (inter_subset_left.trans hkU)) (m y)
  have hy' : y ∈ leaf (K ∩ D) m (m y) := ⟨⟨interior_subset hyi,hyD⟩,rfl⟩
  rw [eq] at k hy'
  refine ⟨_,component hm (isOpen_interior.inter isOpen_interior)
    (inter_subset_left.trans (interior_subset.trans hkU)) k
    (fun z hz => hr _ (hkv (interior_subset hz.1.1))) hy',?_⟩
  exact fun z hz => (connectedComponentIn_subset _ _ hz).1.2

/-- The first filled leaf: the part of the solid inside a flux surface of
the interval on which the invariant `m` has nonzero derivative in the
label. -/
theorem first_shell (d : ClosedData U Γ B p s I T c) (hm : Inv U Γ s I m)
    (hne : ∃ x ∈ U, ∃ y ∈ U, m x ≠ m y) : ∃ w D, Shell U m w D := by
  obtain ⟨f,hf,he⟩ := profile d hm
  obtain ⟨b,hb,hb'⟩ : ∃ b ∈ I, deriv f b ≠ 0 := by
    by_contra! h
    obtain ⟨b,hb⟩ := d.band.2.2.2
    have H := spread d (g := fun z => m z - f b)
      (fun z hz => (hm.1 _ hz).sub analyticAt_const) (fun z hz ht => by
        rw [(he z hz ht).1, sub_eq_zero]
        exact d.band.2.1.is_const_of_deriv_eq_zero d.band.2.2.1.isPreconnected
          (fun t ht => ((hf t ht).differentiableAt (by simp)).differentiableWithinAt)
          (fun _ ht => h _ ht) ht hb)
    obtain ⟨x,hx,y,hy,hh⟩ := hne
    exact hh ((sub_eq_zero.mp (H _ hx)).trans (sub_eq_zero.mp (H _ hy)).symm)
  have ht := d.band.1 hb
  obtain ⟨hk, -⟩ := d.eq.label.enclosed b ht
  have hc : Regular U m (leaf (U \ Γ) s b) := by
    have hd := (hf b hb).hasStrictDerivAt ((hf b hb).differentiableAt (by simp)).hasDerivAt (by simp)
    obtain ⟨J,hJ,hjo,hbj⟩ := mem_nhds_iff.mp
      ((hd.eventually_left_inverse hb').and (d.band.2.1.eventually_mem hb))
    let V := {z ∈ U \ Γ | s z ∈ J ∧ gradient m z ≠ 0}
    have ho : IsOpen V := by
      refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
      have hg := (JointBoozer.contDiffAt_gradient (n := ω) (hm.1 z hz.1.1).contDiffAt).continuousAt
      exact inter_mem ((frameHyp d.eq).isOpen.mem_nhds hz.1) (inter_mem
        (((frameHyp d.eq).contDiffAt_label hz.1).continuousAt (hjo.mem_nhds hz.2.1))
        (hg.eventually_ne hz.2.2))
    refine ⟨d.eq.label.compact b ht, d.eq.label.connected b ht, V, f b, ho,
      fun _ h => h.1.1, fun _ h => h.2.2, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, rfl⟩
      exact ⟨⟨hz,hbj, by rw [(he z hz hb).2]; exact smul_ne_zero hb' (d.eq.label.regular z hz)⟩,
        (he z hz hb).1⟩
    · rintro ⟨⟨hz,hj,-⟩,eq⟩
      have hh := hJ hj
      have ee : f (s z) = f b := (he z hz hh.2).1.symm.trans eq
      exact ⟨hz,hh.1.symm.trans ((congrArg _ ee).trans (hJ hbj).1)⟩
  have ha := connected_above d.eq ht
  obtain ⟨w,hw⟩ := ha.1
  have sub : {z ∈ U \ Γ | b < s z} ⊆ U \ leaf (U \ Γ) s b :=
    fun _ h => ⟨h.1.1,fun hz => h.2.ne' hz.2⟩
  have hu : inside U Γ s b ⊆ U := fun _ h => h.elim (fun h => d.eq.axis.1 h) fun h => h.1.1
  have hh : U \ outside U (leaf (U \ Γ) s b) w ⊆ inside U Γ s b := by
    intro z hz
    by_cases h : z ∈ Γ
    · exact .inl h
    exact .inr ⟨⟨hz.1,h⟩,le_of_not_gt (fun hn => hz.2
      (ha.2.subset_connectedComponentIn hw sub ⟨⟨hz.1,h⟩,hn⟩))⟩
  exact ⟨w,_,(fill hm.1 d.eq.equilibrium.isOpen (connected_solid d.eq.solid).2 hc
    (sub hw) hk hu hh).1⟩

end QS.Inner
